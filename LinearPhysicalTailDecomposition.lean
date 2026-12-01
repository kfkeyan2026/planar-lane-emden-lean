import LinearTranslationAnnulusTools
import LinearPhysicalTranslationIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology
namespace RadialPower.ProjectedLinear
open ProjectionCell ProjectionTail ProjectionSpatial LinearInverse
local notation "Plane" => RadialLaplacian.Plane

theorem physical_cell_log_decomposition (w : ℝ → ℝ) (A q b c L : ℝ)
    (ξ x : Plane) (hx : x ≠ ξ) :
    physicalRadialComponent A q (Real.exp (-L)) ξ w x =
      (A/q)*(q+c-b*L)-((A/q)*b)*Real.log ‖x-ξ‖+
        (A/q)*logTailRemainder w b c (‖x-ξ‖/Real.exp (-L)) := by
  have hn : ‖x-ξ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  dsimp [physicalRadialComponent,logTailRemainder]
  rw [Real.log_div hn (Real.exp_ne_zero _),Real.log_exp]
  simp only [div_eq_mul_inv,mul_comm ‖x-ξ‖ (Real.exp (-L))⁻¹]
  ring

theorem physical_cell_log_decomposition_nhds (w : ℝ → ℝ) (A q b c L : ℝ)
    (ξ x : Plane) (hx : x ≠ ξ) :
    physicalRadialComponent A q (Real.exp (-L)) ξ w =ᶠ[𝓝 x]
      (fun y => (A/q)*(q+c-b*L)-((A/q)*b)*Real.log ‖y-ξ‖+
        (A/q)*logTailRemainder w b c (‖y-ξ‖/Real.exp (-L))) := by
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact physical_cell_log_decomposition w A q b c L ξ y hy

/-- Exponential concentration gives a quantitative reciprocal bound without
introducing an asymptotic smallness assumption. -/
theorem exponential_power_inverse_bound {p lam lam0 a : ℝ}
    (hp : 0 < p) (hlam0 : 0 < lam0) (hlam : lam0 ≤ lam) (ha : 0 < a) :
    (Real.exp (-(p*lam)))^a ≤ (1/(lam0*a))/p := by
  have ht : 0 < p*lam0*a := by positivity
  have he : p*lam0*a ≤ Real.exp (p*lam0*a) := by linarith [Real.add_one_le_exp (p*lam0*a)]
  have hneg : Real.exp (-(p*lam0*a)) ≤ 1/(p*lam0*a) := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le ht he
  calc
    _ = Real.exp (-(p*lam)*a) := by rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    _ ≤ Real.exp (-(p*lam0*a)) := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hlam hp.le])
    _ ≤ 1/(p*lam0*a) := hneg
    _ = (1/(lam0*a))/p := by ring

end RadialPower.ProjectedLinear
