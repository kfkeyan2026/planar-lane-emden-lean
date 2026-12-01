import PaperClosedConformalStress
import PaperC2GaussFunctional
import PaperC2ClosedRegularity
import PaperClassicalEnergy
import ArxivConcentration

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.AllPathSourceRobin PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy.Actual
open RadialPower RadialPower.ReducedEquations
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.BoundaryFlux
local notation "Plane" => PlanarPDE.Plane

def closedDivergence (Ω : Set Plane) (X : Plane→Plane) (x : Plane) : ℝ :=
  (fderivWithin ℝ X (closure Ω) x (EuclideanSpace.single 0 1)) 0+
    (fderivWithin ℝ X (closure Ω) x (EuclideanSpace.single 1 1)) 1

theorem closedDivergence_eq {Ω : Set Plane} (hΩ : IsOpen Ω)
    (X : Plane→Plane) {x : Plane} (hx : x∈Ω) :
    closedDivergence Ω X x=planarDivergence X x := by
  simp only [closedDivergence,planarDivergence,
    fderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hx) subset_closure)]

theorem closedDivergence_continuousOn {Ω : Set Plane}
    (hud : UniqueDiffOn ℝ (closure Ω)) {X : Plane→Plane}
    (hX : ContDiffOn ℝ 1 X (closure Ω)) :
    ContinuousOn (closedDivergence Ω X) (closure Ω) := by
  have hd := hX.continuousOn_fderivWithin hud (by norm_num : (1:ℕ∞ω)≤1)
  have hcomp (i : Fin 2) : ContinuousOn
      (fun x=>(fderivWithin ℝ X (closure Ω) x (EuclideanSpace.single i 1)) i) (closure Ω) :=
    (PiLp.proj 2 (fun _ : Fin 2=>ℝ) i : Plane→L[ℝ] ℝ).continuous.comp_continuousOn
      (hd.clm_apply continuousOn_const)
  exact (hcomp 0).add (hcomp 1)

theorem nonlinearEnergy_continuousOn_closure (D : Domain) {p q : ℝ}
    (hp : 0<p) (hq : 0<q) (Z : Solution D p q) :
    ContinuousOn (nonlinearEnergy p q Z.u Z.v) (closure D.region) :=
  (((ProjectedLinear.max_rpow_contDiff_one (p:=q+1) (by linarith)).continuous.comp_continuousOn
    Z.continuous_u).div_const _).add
    (((ProjectedLinear.max_rpow_contDiff_one (p:=p+1) (by linarith)).continuous.comp_continuousOn
      Z.continuous_v).div_const _)

theorem solution_nonlinearEnergy_domain_integral (D : Domain) {p q : ℝ}
    (hp : 1<p) (hq : 1<q) (Z : Solution D p q) :
    (∫x in D.region,nonlinearEnergy p q Z.u Z.v x)=sigma p q*solutionEnergy Z := by
  have hu := domain_positive_power_integrable D Z.continuous_u (b:=q+1) (by linarith)
  have hv := domain_positive_power_integrable D Z.continuous_v (b:=p+1) (by linarith)
  obtain ⟨_,hEV,hVU⟩ := LevelTest.solution_energy D hp hq Z
  have he : (∫x in D.region,nonlinearEnergy p q Z.u Z.v x)=
      ∫x in D.region,(Z.u x)^(q+1)/(q+1)+(Z.v x)^(p+1)/(p+1) := by
    apply setIntegral_congr_fun D.isOpen.measurableSet
    intro x hx
    simp only [nonlinearEnergy,max_eq_left (Z.positive_u x hx).le,max_eq_left (Z.positive_v x hx).le]
  rw [he,integral_add (hu.div_const _) (hv.div_const _),integral_div,integral_div,←hVU,←hEV]
  unfold sigma solutionEnergy
  ring

theorem nonlinearEnergy_divergence_integrable (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 0<p) (hq : 0<q) (Z : Solution D p q)
    {X : Plane→Plane} (hX : ContDiffOn ℝ 1 X (closure D.region)) :
    IntegrableOn (fun x=>nonlinearEnergy p q Z.u Z.v x*planarDivergence X x) D.region := by
  have hc := (nonlinearEnergy_continuousOn_closure D hp hq Z).mul
    (closedDivergence_continuousOn (BoundaryGeometry.finite_C2_uniqueDiffOn_closure D.isOpen hg) hX)
  have hi : IntegrableOn (fun x=>nonlinearEnergy p q Z.u Z.v x*closedDivergence D.region X x) D.region :=
    (hc.integrableOn_compact D.compact).mono_set subset_closure
  apply hi.congr
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  rw [closedDivergence_eq D.isOpen X hx]

/-- Genuine conformal Pohozaev identity on the original C2 domain. The field
is an intermediate input; its existence is discharged by the geometric branch. -/
theorem conformal_boundary_flux_identity (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (Γ : BoundaryGaussFunctional D) {p q : ℝ} (hp : 0<p) (hq : 0<q)
    (Z : Solution D p q) (X : Plane→Plane)
    (hX : ContDiffOn ℝ 1 X (closure D.region))
    (hCR : ∀x∈D.region,ConformalDifferential (fderiv ℝ X x)) :
    Γ.flux (fun x=>covectorStress (fderivWithin ℝ Z.u (closure D.region) x)
      (fderivWithin ℝ Z.v (closure D.region) x) (X x))=
      ∫x in D.region,nonlinearEnergy p q Z.u Z.v x*planarDivergence X x := by
  obtain ⟨hu,hv⟩ := BoundaryRegularity.solution_closed_C1 D hg hp hq Z
  let F := closedVectorStress D.region p q Z.u Z.v X
  have hFc : ContinuousOn F (closure D.region) := closedVectorStress_continuousOn
    (BoundaryGeometry.finite_C2_uniqueDiffOn_closure D.isOpen hg) hp hq hu hv X hX.continuousOn
  have hi (x : Plane) (hx : x∈D.region) : ContDiffAt ℝ 1 F x ∧
      planarDivergence F x=nonlinearEnergy p q Z.u Z.v x*planarDivergence X x := by
    apply closedVectorStress_interior D.isOpen hp hq X hx (Z.smooth_u x hx) (Z.smooth_v x hx)
      ((hX x (subset_closure hx)).contDiffAt (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure))
      (hCR x hx)
    · simpa only [max_eq_left (Z.positive_v x hx).le] using Z.equation_u x hx
    · simpa only [max_eq_left (Z.positive_u x hx).le] using Z.equation_v x hx
  have hdiv : planarDivergence F =ᵐ[volume.restrict D.region]
      fun x=>nonlinearEnergy p q Z.u Z.v x*planarDivergence X x := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact (hi x hx).2
  have hfi : IntegrableOn (planarDivergence F) D.region :=
    (nonlinearEnergy_divergence_integrable D hg hp hq Z hX).congr hdiv.symm
  calc
    _ = Γ.flux F := Γ.congr (fun x hx=>
      (closedVectorStress_eq_covectorStress D.region hp hq Z.u Z.v X x
        (Z.boundary_u x hx) (Z.boundary_v x hx)).symm)
    _ = ∫x in D.region,planarDivergence F x :=
      (Γ.gauss hFc (fun x hx=>(hi x hx).1.contDiffWithinAt) hfi).symm
    _ = _ := integral_congr_ae hdiv

theorem conformal_boundary_flux_upper (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (X : Plane→Plane) (hX : ContDiffOn ℝ 1 X (closure D.region))
    (hCR : ∀x∈D.region,ConformalDifferential (fderiv ℝ X x)) :
    ∃ C : ℝ,0<C ∧ ∀Γ : BoundaryGaussFunctional D,∀p q : ℝ,2≤p →2≤q →∀Z : Solution D p q,
      Γ.flux (fun x=>covectorStress (fderivWithin ℝ Z.u (closure D.region) x)
        (fderivWithin ℝ Z.v (closure D.region) x) (X x)) ≤ C*sigma p q*solutionEnergy Z := by
  obtain ⟨B,hB⟩ := D.compact.exists_bound_of_continuousOn
    (closedDivergence_continuousOn (BoundaryGeometry.finite_C2_uniqueDiffOn_closure D.isOpen hg) hX)
  refine ⟨max B 0+1,by positivity,?_⟩
  intro Γ p q hp hq Z
  have hp0 : 0<p := by linarith
  have hq0 : 0<q := by linarith
  have hV : IntegrableOn (nonlinearEnergy p q Z.u Z.v) D.region :=
    ((nonlinearEnergy_continuousOn_closure D hp0 hq0 Z).integrableOn_compact D.compact).mono_set subset_closure
  rw [conformal_boundary_flux_identity D hg Γ hp0 hq0 Z X hX hCR]
  calc
    _ ≤ ∫x in D.region,nonlinearEnergy p q Z.u Z.v x*(max B 0+1) := by
      apply integral_mono_ae (nonlinearEnergy_divergence_integrable D hg hp0 hq0 Z hX)
        (hV.mul_const _)
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      apply mul_le_mul_of_nonneg_left
      · rw [←closedDivergence_eq D.isOpen X hx]
        have hh := (le_abs_self (closedDivergence D.region X x)).trans
          (by simpa only [Real.norm_eq_abs] using hB x (subset_closure hx))
        exact hh.trans (by linarith [le_max_left B 0])
      · unfold nonlinearEnergy
        positivity
    _ = _ := by
      rw [integral_mul_const,solution_nonlinearEnergy_domain_integral D (by linarith) (by linarith) Z]
      ring

end PlanarArxiv.BoundaryFlux
