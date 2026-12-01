import ProjectionAmplitudes
import RadialC2FromSmoothSource

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter RadialShooting PlanarRadial
open scoped ContDiff Topology

namespace RadialShooting
open DifferentialGeometry.Integral

theorem RegularEquation.radial_contDiff_three_of_source_C2
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w dw f : ℝ → ℝ} (eqn : RegularEquation w dw f) (hd0 : dw 0 = 0)
    (hf : ContDiff ℝ 2 (fun x : E => f ‖x‖)) :
    ContDiff ℝ 3 (fun x : E => w ‖x‖) := by
  have ha : ContDiff ℝ 2 (fun x : E => massAverage f ‖x‖) := by
    have hi : ContDiffOn ℝ 2 (radialIntegral 1 (fun x : E => f ‖x‖)) univ :=
      contDiffOn_radialIntegral (2 : ℕ∞) 1 isOpen_univ (starConvex_univ 0) hf.contDiffOn
    have heq : (fun x : E => massAverage f ‖x‖) =
        radialIntegral 1 (fun x : E => f ‖x‖) := funext (massAverage_radial_eq_integral f)
    rw [heq]
    exact contDiffOn_univ.mp hi
  exact contDiff_succ_iff_hasFDerivAt.mpr
    ⟨fun x => massAverage f ‖x‖ • innerSL ℝ x,
      ha.smul (innerSL ℝ).contDiff, eqn.radial_hasFDerivAt_massAverage hd0⟩
end RadialShooting

namespace RadialPower.ProjectedLinear
open ProjectionCell

/-- Actual global planar regularity, including the centre and source threshold. -/
theorem actual_power_planar_C3 {p q s : ℝ} (a : PowerSolution p q s)
    (hp : 2 < p) (hq : 2 < q) :
    ContDiff ℝ 3 (fun x : RadialLaplacian.Plane => a.u ‖x‖) ∧
    ContDiff ℝ 3 (fun x : RadialLaplacian.Plane => a.v ‖x‖) := by
  have hp1 : 1 < p := by linarith
  have hq1 : 1 < q := by linarith
  have hc := actual_power_planar_source_C1 a hp1 hq1
  have hu := a.equation_u.radial_contDiff_two_of_source_C1 a.initial_du hc.1
  have hv := a.equation_v.radial_contDiff_two_of_source_C1 a.initial_dv hc.2
  have hfu : ContDiff ℝ 2 (fun x : RadialLaplacian.Plane => -powerSource p (a.v ‖x‖)) :=
    ((powerSource_argument_contDiff 2 (by linarith) (by simpa using hp)).comp hv).neg
  have hfv : ContDiff ℝ 2 (fun x : RadialLaplacian.Plane => -powerSource q (a.u ‖x‖)) :=
    ((powerSource_argument_contDiff 2 (by linarith) (by simpa using hq)).comp hu).neg
  exact ⟨a.equation_u.radial_contDiff_three_of_source_C2 a.initial_du hfu,
    a.equation_v.radial_contDiff_three_of_source_C2 a.initial_dv hfv⟩

/-- Every finite physical cell is truly C3, not merely assigned nested derivative values. -/
theorem actual_physical_cells_C3 {p q s : ℝ} (a : PowerSolution p q s)
    (hp : 2 < p) (hq : 2 < q) (A B : ℝ) {δ : ℝ} (hδ : 0 < δ) (ξ : RadialLaplacian.Plane) :
    ContDiff ℝ 3 (fun x : RadialLaplacian.Plane =>
      (A/q)*(q+a.u (δ⁻¹*‖x-ξ‖))) ∧
    ContDiff ℝ 3 (fun x : RadialLaplacian.Plane =>
      (B/p)*(p+a.v (δ⁻¹*‖x-ξ‖))) := by
  have hc := actual_power_planar_C3 a hp hq
  have hscale : ContDiff ℝ 3 (fun x : RadialLaplacian.Plane => δ⁻¹ • (x-ξ)) :=
    (contDiff_const : ContDiff ℝ 3 (fun _ : RadialLaplacian.Plane => δ⁻¹)).smul (contDiff_id.sub contDiff_const)
  have he (x : RadialLaplacian.Plane) : ‖δ⁻¹ • (x-ξ)‖ = δ⁻¹*‖x-ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)]
  constructor
  · simpa only [Function.comp_def, he] using
      (contDiff_const.mul (contDiff_const.add (hc.1.comp hscale)))
  · simpa only [Function.comp_def, he] using
      (contDiff_const.mul (contDiff_const.add (hc.2.comp hscale)))
end RadialPower.ProjectedLinear

#print axioms RadialShooting.RegularEquation.radial_contDiff_three_of_source_C2
#print axioms RadialPower.ProjectedLinear.actual_power_planar_C3
#print axioms RadialPower.ProjectedLinear.actual_physical_cells_C3

