import LinearSignedBlowupIntegral
import ResidualIntegralKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.LinearInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A genuine local power majorant controls the signed potential times a
bounded solution through the entire expanding rescaled core. -/
theorem fixed_core_potential_product_limit {Ω : Set E} {ρ m C M : ℝ}
    (hρ : 0 < ρ) (hm : 2 < m) (hC : 0 ≤ C) (hM : 0 ≤ M)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    {ξ : ℕ → E} {ξ₀ : E} (hξ : Tendsto ξ atTop (𝓝 ξ₀))
    (hinside : ball ξ₀ ρ ⊆ Ω)
    {A v : ℕ → E → ℝ} (hA : ∀ n, ContinuousOn (A n) Ω)
    (hv : ∀ n, ContinuousOn (v n) Ω) (hb : ∀ n x, x ∈ Ω → |v n x| ≤ M)
    (hpot : ∀ᶠ n in atTop, ∀ x, x ∈ Ω → x ∈ ball (ξ n) (3*ρ) →
      (δ n)^2*|A n x| ≤ C*(1+‖x-ξ n‖/δ n)^(-m))
    {A₀ V : E → ℝ}
    (hAl : ∀ y, Tendsto (fun n => (δ n)^2*A n (ξ n+δ n • y)) atTop (𝓝 (A₀ y)))
    (hvl : ∀ y, Tendsto (fun n => v n (ξ n+δ n • y)) atTop (𝓝 (V y))) :
    Tendsto (fun n => ∫ x in ball ξ₀ ρ, A n x*v n x) atTop (𝓝 (∫ y:E,A₀ y*V y)) := by
  classical
  apply signed_blowup_core_integral_tendsto measurableSet_ball hδ ξ
    (Eventually.of_forall (fun n => ((hA n).mul (hv n)).mono hinside))
  · intro y
    have hy : Tendsto (fun n => ξ n+δ n • y) atTop (𝓝 ξ₀) := by
      simpa only [zero_smul, add_zero] using hξ.add (hδ0.smul_const y)
    exact hy.eventually (ball_mem_nhds ξ₀ hρ)
  · exact (Residual.integrable_decay m hm).const_mul (C*M)
  · filter_upwards [hpot, hξ.eventually (ball_mem_nhds ξ₀ hρ)] with n hn hcenter
    intro y
    let x := ξ n+δ n • y
    by_cases hx : x ∈ ball ξ₀ ρ
    · have hlocal : x ∈ ball (ξ n) (3*ρ) := by
        apply (dist_triangle x ξ₀ (ξ n)).trans_lt
        have hc : dist ξ₀ (ξ n) < ρ := by simpa only [dist_comm] using hcenter
        exact (add_lt_add hx hc).trans (by linarith)
      have hpot' := hn x (hinside hx) hlocal
      have hnorm : ‖x-ξ n‖/δ n=‖y‖ := by
        dsimp only [x]
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hδ n)]
        field_simp [(hδ n).ne']
      rw [hnorm] at hpot'
      rw [indicator_of_mem hx, abs_mul, abs_of_nonneg (sq_nonneg _), Pi.mul_apply, abs_mul]
      calc
        _ = ((δ n)^2*|A n x|)*|v n x| := by ring
        _ ≤ (C*(1+‖y‖)^(-m))*|v n x| :=
          mul_le_mul_of_nonneg_right hpot' (abs_nonneg _)
        _ ≤ (C*(1+‖y‖)^(-m))*M := mul_le_mul_of_nonneg_left
          (hb n x (hinside hx)) (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))
        _ = (C*M)*(1+‖y‖)^(-m) := by ring
    · rw [indicator_of_notMem hx, mul_zero, abs_zero]
      exact mul_nonneg (mul_nonneg hC hM) (Real.rpow_nonneg (by positivity) _)
  · intro y
    simpa only [Pi.mul_apply, mul_assoc] using (hAl y).mul (hvl y)

end RadialPower.LinearInverse
