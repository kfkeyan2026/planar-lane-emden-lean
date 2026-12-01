import FiniteExpansionArgumentRegularity
import FinitePowerExistence
import RadialC2FromSmoothSource
import DiskRadialFamilyPlanar
import PlaneLogBarrier

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory PlanarRadial RadialShooting InnerProductSpace
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionCell

abbrev Plane := RadialLaplacian.Plane

theorem actual_power_planar_source_C1 {p q s : ℝ} (a : PowerSolution p q s)
    (hp : 1 < p) (hq : 1 < q) :
    ContDiff ℝ 1 (fun x : Plane => -powerSource p (a.v ‖x‖)) ∧
    ContDiff ℝ 1 (fun x : Plane => -powerSource q (a.u ‖x‖)) := by
  have hu : ContDiff ℝ 1 (fun x : Plane => a.u ‖x‖) :=
    radial_contDiff_one a.equation_u.continuous_slope a.equation_u.derivative a.initial_du
  have hv : ContDiff ℝ 1 (fun x : Plane => a.v ‖x‖) :=
    radial_contDiff_one a.equation_v.continuous_slope a.equation_v.derivative a.initial_dv
  exact ⟨((powerSource_argument_contDiff 1 (zero_lt_one.trans hp) (by simpa using hp)).comp hv).neg,
    ((powerSource_argument_contDiff 1 (zero_lt_one.trans hq) (by simpa using hq)).comp hu).neg⟩

theorem scaled_regular_C2_laplacian {w dw f : ℝ → ℝ}
    (eqn : RegularEquation w dw f) (hd0 : dw 0 = 0)
    (hf : ContDiff ℝ 1 (fun x : Plane => f ‖x‖)) (A : ℝ) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ 2 (fun x : Plane => A*w (R*‖x‖)) ∧
    ∀ x : Plane, Laplacian.laplacian (fun y : Plane => A*w (R*‖y‖)) x =
      A*R^2*f (R*‖x‖) := by
  have hscale : ContDiff ℝ 1 (fun x : Plane => f (R*‖x‖)) := by
    have hh := hf.comp ((contDiff_const (c := R)).smul (contDiff_id : ContDiff ℝ 1 (id : Plane → Plane)))
    change ContDiff ℝ 1 (fun x : Plane => f ‖R • x‖) at hh
    simpa only [Function.comp_def,Pi.smul_apply,id_eq,norm_smul,Real.norm_eq_abs,abs_of_pos hR] using hh
  have hs := DiskRadialFamily.regular_scale eqn A hR
  have hd : A*R*dw (R*0)=0 := by simp [hd0]
  have hsource : ContDiff ℝ 1 (fun x : Plane => A*R^2*f (R*‖x‖)) := contDiff_const.mul hscale
  exact ⟨hs.radial_contDiff_two_of_source_C1 hd hsource,
    hs.radial_laplacian_of_source_C1 hd hsource⟩

/-- The actual physical cell rescaling, with classical planar derivatives
at every point, including its centre. -/
theorem physical_component_C2_laplacian {w dw f : ℝ → ℝ}
    (eqn : RegularEquation w dw f) (hd0 : dw 0 = 0)
    (hf : ContDiff ℝ 1 (fun x : Plane => f ‖x‖))
    (A : ℝ) {q δ : ℝ} (hq : 0 < q) (hδ : 0 < δ) (ξ : Plane) :
    ContDiff ℝ 2 (fun x : Plane => (A/q)*(q+w (δ⁻¹*‖x-ξ‖))) ∧
    ∀ x : Plane,
      Laplacian.laplacian (fun y : Plane => (A/q)*(q+w (δ⁻¹*‖y-ξ‖))) x =
        (A/q)*(δ⁻¹)^2*f (δ⁻¹*‖x-ξ‖) := by
  have hh := scaled_regular_C2_laplacian eqn hd0 hf (A/q) (inv_pos.mpr hδ)
  have hc : ContDiff ℝ 2 (fun x : Plane => (A/q)*w (δ⁻¹*‖x-ξ‖)) :=
    hh.1.comp (contDiff_id.sub contDiff_const)
  have he : (fun x : Plane => (A/q)*(q+w (δ⁻¹*‖x-ξ‖))) =
      (fun x : Plane => A+(A/q)*w (δ⁻¹*‖x-ξ‖)) := by
    funext x
    field_simp [hq.ne']
  rw [he]
  refine ⟨contDiff_const.add hc,?_⟩
  intro x
  change Laplacian.laplacian ((fun _ : Plane => A)+
    (fun y : Plane => (A/q)*w (δ⁻¹*‖y-ξ‖))) x = _
  rw [(contDiffAt_const : ContDiffAt ℝ 2 (fun _ : Plane => A) x).laplacian_add hc.contDiffAt,
    laplacian_const,Pi.zero_apply,zero_add]
  exact (PlaneLiouville.laplacian_translate (fun y : Plane => (A/q)*w (δ⁻¹*‖y‖)) ξ x).trans
    (hh.2 (x-ξ))

theorem positive_power_physical_rescaling {B p : ℝ} (hB : 0 < B) (hp : 0 < p) (z : ℝ) :
    (max ((B/p)*(p+z)) 0)^p = B^p*powerSource p z := by
  have he : (B/p)*(p+z)=B*(1+z/p) := by field_simp [hp.ne']
  rw [he,show max (B*(1+z/p)) 0=B*max (1+z/p) 0 by
    rw [mul_max_of_nonneg _ _ hB.le,mul_zero]]
  exact Real.mul_rpow hB.le (le_max_right _ _)

/-- The exact positive-part PDEs of the manuscript's two physical cells.
The two displayed prefactor balances are precisely the original scale
constraints; no PDE or regularity assertion about the cells is assumed. -/
theorem actual_physical_cell_equations {p q s A B δ : ℝ}
    (a : PowerSolution p q s) (hp : 1 < p) (hq : 1 < q)
    (hA : 0 < A) (hB : 0 < B) (hδ : 0 < δ) (ξ : Plane)
    (hbalU : δ^2*q*B^p/A=1) (hbalV : δ^2*p*A^q/B=1) :
    let U := fun x : Plane => (A/q)*(q+a.u (δ⁻¹*‖x-ξ‖))
    let V := fun x : Plane => (B/p)*(p+a.v (δ⁻¹*‖x-ξ‖))
    ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧ ∀ x : Plane,
      -Laplacian.laplacian U x=(max (V x) 0)^p ∧
      -Laplacian.laplacian V x=(max (U x) 0)^q := by
  have hf := actual_power_planar_source_C1 a hp hq
  have hU := physical_component_C2_laplacian a.equation_u a.initial_du hf.1 A
    (zero_lt_one.trans hq) hδ ξ
  have hV := physical_component_C2_laplacian a.equation_v a.initial_dv hf.2 B
    (zero_lt_one.trans hp) hδ ξ
  have hcoefU : (A/q)*(δ⁻¹)^2=B^p := by
    have he := (div_eq_one_iff_eq hA.ne').mp hbalU
    rw [←he]
    field_simp [hδ.ne',(zero_lt_one.trans hq).ne']
  have hcoefV : (B/p)*(δ⁻¹)^2=A^q := by
    have he := (div_eq_one_iff_eq hB.ne').mp hbalV
    rw [←he]
    field_simp [hδ.ne',(zero_lt_one.trans hp).ne']
  refine ⟨hU.1,hV.1,?_⟩
  intro x
  constructor
  · rw [hU.2 x,positive_power_physical_rescaling hB (zero_lt_one.trans hp),hcoefU]
    ring
  · rw [hV.2 x,positive_power_physical_rescaling hA (zero_lt_one.trans hq),hcoefV]
    ring

end RadialPower.ProjectionCell

#print axioms RadialPower.ProjectionCell.actual_power_planar_source_C1
#print axioms RadialPower.ProjectionCell.scaled_regular_C2_laplacian
#print axioms RadialPower.ProjectionCell.physical_component_C2_laplacian
#print axioms RadialPower.ProjectionCell.positive_power_physical_rescaling
#print axioms RadialPower.ProjectionCell.actual_physical_cell_equations
