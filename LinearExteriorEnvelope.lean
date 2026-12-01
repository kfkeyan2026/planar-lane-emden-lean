import ResidualGlobalPotential
import ResidualRescaledDecay

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped Topology BigOperators

namespace RadialPower.LinearInverse

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem finite_decay_exterior_envelope {I : Type*} [Fintype I]
    {m : ℝ} (hm : 2 < m) (δ : ℕ → I → ℝ) (hδ : ∀ n i, 0 < δ n i)
    (hδ0 : ∀ i, Tendsto (fun n => δ n i) atTop (𝓝 0))
    (ξn : ℕ → I → E) (ξ : I → E)
    (hξ : ∀ i, Tendsto (fun n => ξn n i) atTop (𝓝 (ξ i)))
    {r : ℝ} (hr : 0 < r) :
    ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ x : E, x ∉ ⋃ i, ball (ξ i) r →
        (∑ i, Residual.potentialBubbleTail m (δ n i) (ξn n i) x) ≤ b n := by
  classical
  let b : ℕ → ℝ :=
    fun n => ∑ i, (r / 2) ^ (-m) * (δ n i) ^ (m - 2)
  have hrhalf : 0 < r / 2 := half_pos hr
  refine ⟨b, ?_, ?_, ?_⟩
  · intro n
    change 0 ≤ ∑ i, (r / 2) ^ (-m) * (δ n i) ^ (m - 2)
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg
        (Real.rpow_nonneg (le_of_lt hrhalf) _)
        (Real.rpow_nonneg (le_of_lt (hδ n i)) _)
  · have hp : ∀ i, Tendsto (fun n => (δ n i) ^ (m - 2))
        atTop (𝓝 (0 : ℝ)) := by
      intro i
      exact (hδ0 i).rpow_const_nhds_zero (by linarith)
    have ht :
        Tendsto
          (fun n => ∑ i, (r / 2) ^ (-m) * (δ n i) ^ (m - 2))
          atTop (𝓝 (∑ _i : I, (r / 2) ^ (-m) * (0 : ℝ))) := by
      exact tendsto_finsetSum Finset.univ fun i _ =>
        (tendsto_const_nhds :
          Tendsto (fun _ : ℕ => (r / 2) ^ (-m))
            atTop (𝓝 ((r / 2) ^ (-m)))).mul (hp i)
    simpa [b] using ht
  · have hcenters :
        ∀ᶠ n in atTop, ∀ i, dist (ξn n i) (ξ i) < r / 2 := by
      apply Filter.eventually_all.mpr
      intro i
      simpa only [Metric.mem_ball] using
        (hξ i).eventually (Metric.ball_mem_nhds (ξ i) hrhalf)
    filter_upwards [hcenters] with n hn
    intro x hx
    change
      (∑ i, Residual.potentialBubbleTail m (δ n i) (ξn n i) x) ≤
        ∑ i, (r / 2) ^ (-m) * (δ n i) ^ (m - 2)
    apply Finset.sum_le_sum
    intro i _
    have hout : r ≤ dist x (ξ i) := by
      by_contra h
      apply hx
      exact Set.mem_iUnion.mpr
        ⟨i, Metric.mem_ball.mpr (lt_of_not_ge h)⟩
    have hd : r / 2 ≤ dist x (ξn n i) := by
      have htriangle := dist_triangle x (ξn n i) (ξ i)
      have hcenter := hn i
      linarith
    have hnorm : r / 2 ≤ ‖x - ξn n i‖ := by
      simpa only [dist_eq_norm] using hd
    exact Residual.rescaled_tail
      (δ n i) (r / 2) ‖x - ξn n i‖ m
      (hδ n i) hrhalf hnorm (le_of_lt hm)

end RadialPower.LinearInverse
