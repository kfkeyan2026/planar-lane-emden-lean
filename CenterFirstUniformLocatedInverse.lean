import CenterFirstLocatedInverse

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations

/-- The same previously chosen zero has the uniform first correction.
The threshold and error constant depend only on the actual canonical
Taylor/Lipschitz constants and the common location/remainder bounds. -/
theorem uniform_located_zero_first_correction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G S : E → E) (H : E ≃L[ℝ] E) {x₀ : E} {K : Set E}
    (hx₀ : x₀ ∈ K) (hG₀ : G x₀ = 0) (hH : fderiv ℝ G x₀ = H.toContinuousLinearMap)
    {κ₀ r L Ls B A : ℝ} (hk₀ : 0 < κ₀) (hr : 0 < r)
    (hL : 0 ≤ L) (hLs : 0 ≤ Ls) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (htaylor : ∀ x ∈ ball x₀ r,
      ‖G x-G x₀-fderiv ℝ G x₀ (x-x₀)‖ ≤ L*‖x-x₀‖^2)
    (hS : ∀ x ∈ K, ∀ y ∈ K, ‖S x-S y‖ ≤ Ls*‖x-y‖) :
    ∃ P C : ℝ, 1 < P ∧ 0 < C ∧ ∀ p ≥ P, ∀ κ : ℝ, κ₀ ≤ κ →
      ∀ (F : E → E) (x : E), x ∈ K → F x = 0 → ‖x-x₀‖ ≤ B/p →
      ‖F x-G x+(4*Real.pi*(1+κ⁻¹)/p) • S x‖ ≤ A/p^2 →
      ‖x-x₀-(4*Real.pi*(1+κ⁻¹)/p) • H.symm (S x₀)‖ ≤ C/p^2 := by
  let Cκ : ℝ := 4*Real.pi*(1+κ₀⁻¹)
  have hCκ : 0 ≤ Cκ := by dsimp [Cκ]; positivity
  let C : ℝ := 1+‖H.symm.toContinuousLinearMap‖*(L*B^2+Cκ*Ls*B+A)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨2+B/r, C, by have := div_nonneg hB hr.le; linarith, hC, ?_⟩
  intro p hp κ hκ F x hx hzero hloc hrem
  have hp0 : 0 < p := by have := div_nonneg hB hr.le; linarith
  have hκ0 : 0 < κ := hk₀.trans_le hκ
  have hinv : κ⁻¹ ≤ κ₀⁻¹ := inv_le_inv₀ hκ0 hk₀ |>.2 hκ
  have hc : |4*Real.pi*(1+κ⁻¹)| ≤ Cκ := by
    rw [abs_of_nonneg (by positivity : 0 ≤ 4*Real.pi*(1+κ⁻¹))]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hinv) (by positivity)
  have hBr : B/p < r := by
    apply (div_lt_iff₀ hp0).mpr
    have hp' := mul_le_mul_of_nonneg_left hp hr.le
    have hcancel : r*(2+B/r)=2*r+B := by field_simp
    rw [hcancel] at hp'
    nlinarith
  have hxball : x ∈ ball x₀ r := by
    rw [mem_ball, dist_eq_norm]
    exact hloc.trans_lt hBr
  have ht := htaylor x hxball
  rw [hH] at ht
  have hh := located_zero_first_order_bound G S F H hL hLs hB hCκ hp0 hc
    hG₀ hzero hloc ht (hS x hx x₀ hx₀) hrem
  exact hh.trans (div_le_div_of_nonneg_right (by dsimp [C]; linarith) (sq_nonneg p))

end RadialPower.ReducedEquations
