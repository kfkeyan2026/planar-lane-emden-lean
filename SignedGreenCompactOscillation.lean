import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace RadialPower.SignedGreen

/-- Compactness provides a genuine boundedness constant and a common spatial
modulus for every core. No first moment of any concentrated source enters. -/
theorem compact_test_bounds_and_oscillation
    {X I : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) (ψ : X → ℝ) (hψ : ContinuousOn ψ K)
    (ξ : I → X) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hballs : ∀ i, Metric.ball (ξ i) r₀ ⊆ K) :
    (∃ B > 0, ∀ x ∈ K, |ψ x| ≤ B) ∧
    ∀ ε > 0, ∃ r > 0, r ≤ r₀ ∧
      ∀ i x, x ∈ Metric.ball (ξ i) r → |ψ x - ψ (ξ i)| ≤ ε := by
  constructor
  · obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hψ
    refine ⟨|B| + 1, by positivity, ?_⟩
    intro x hx
    have hb : |ψ x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x hx
    exact hb.trans (by linarith [le_abs_self B])
  · intro ε hε
    obtain ⟨d, hd, hm⟩ := Metric.uniformContinuousOn_iff.1
      (hK.uniformContinuousOn_of_continuous hψ) ε hε
    refine ⟨min r₀ d, lt_min hr₀ hd, min_le_left _ _, ?_⟩
    intro i x hx
    have hxK := hballs i (Metric.ball_subset_ball (min_le_left r₀ d) hx)
    have hcK := hballs i (Metric.mem_ball_self hr₀)
    have hdist : dist x (ξ i) < d := hx.trans_le (min_le_right _ _)
    simpa only [Real.dist_eq] using (hm x hxK (ξ i) hcK hdist).le

end RadialPower.SignedGreen
