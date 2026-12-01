import DiskEndpointInnerLocalValues
import DiskEndpointInnerPlanarRegularity
import EndpointPlanarParameter

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower
open scoped Topology
namespace DiskEndpointInner

theorem local_source_bound (T R : ℝ) (hT : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀p q τ : ℝ,
      0 < p → 0 < q → 1/p ≤ δ → 1/q ≤ δ → 0 ≤ τ → τ ≤ T →
      ∀a : PowerSolution p q τ, ∀b : EndpointRadial.Solution τ,
      ∀r∈Icc 0 R,|-powerSource p (a.w r)-(-Real.exp (b.w r))|+
        |-(τ*powerSource q (a.z r))-(-(τ*Real.exp (b.z r)))| ≤ K*(1/p+1/q) := by
  obtain ⟨δ₁,K₁,hδ₁,hK₁,hval⟩ := local_value_bound T R hT hR
  let A := (1+T)*R^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨δ₂,C,hδ₂,hC,hsrc⟩ := parameterPower_compact_zero_error A hA
  let L := 1+T
  let K := L*(C+K₁)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨min δ₁ δ₂,K,lt_min hδ₁ hδ₂,by dsimp [K,L]; positivity,?_⟩
  intro p q τ hp hq hpd hqd hτ hτT a b r hr
  have hP := (one_div_pos.mpr hp).le
  have hQ := (one_div_pos.mpr hq).le
  have hvalue := hval p q τ hp hq (hpd.trans (min_le_left _ _))
    (hqd.trans (min_le_left _ _)) hτ hτT a b r hr
  have hab := a.compact_argument_bounds hp hq hτ hτT hr
  have hfa : |powerSource p (a.w r)-Real.exp (a.w r)| ≤ C*(1/p) := by
    rw [←parameterPower_inverse_eq_source hp]
    exact hsrc (1/p) (a.w r) ⟨hP,hpd.trans (min_le_right _ _)⟩ (abs_le.mp hab.2)
  have hga : |powerSource q (a.z r)-Real.exp (a.z r)| ≤ C*(1/q) := by
    rw [←parameterPower_inverse_eq_source hq]
    exact hsrc (1/q) (a.z r) ⟨hQ,hqd.trans (min_le_right _ _)⟩ (abs_le.mp hab.1)
  have hz := exp_difference_le (a.central_bounds hτ r hr.1).1 (b.central_bounds hτ r hr.1).1
  have hw := exp_difference_le (a.central_bounds hτ r hr.1).2 (b.central_bounds hτ r hr.1).2
  rw [Real.exp_zero,one_mul] at hz hw
  have hfw := (abs_sub_le (powerSource p (a.w r)) (Real.exp (a.w r)) (Real.exp (b.w r))).trans (add_le_add hfa hw)
  have hfz := (abs_sub_le (powerSource q (a.z r)) (Real.exp (a.z r)) (Real.exp (b.z r))).trans (add_le_add hga hz)
  simp only [neg_sub_neg,abs_sub_comm (Real.exp (b.w r)),←mul_sub,abs_mul,
    abs_of_nonneg hτ,abs_sub_comm (Real.exp (b.z r))]
  have hτmul := mul_le_mul_of_nonneg_left hfz hτ
  have hTmul := mul_le_mul_of_nonneg_right hτT (add_nonneg (mul_nonneg hC.le hQ) (abs_nonneg (a.z r-b.z r)))
  have hpre : |powerSource p (a.w r)-Real.exp (b.w r)|+
      τ*|powerSource q (a.z r)-Real.exp (b.z r)| ≤
      L*C*(1/p+1/q)+L*(|a.z r-b.z r|+|a.w r-b.w r|) := by
    dsimp [L]
    nlinarith [mul_nonneg hT (mul_nonneg hC.le hP),
      mul_nonneg hT (abs_nonneg (a.w r-b.w r)),abs_nonneg (a.z r-b.z r),mul_nonneg hC.le hQ]
  have hv := mul_le_mul_of_nonneg_left hvalue hL
  dsimp [K]
  nlinarith only [hpre,hv]

end DiskEndpointInner
