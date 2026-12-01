import MatchingGreenLogDifferential

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.MatchingGreen
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Every true joint derivative of the concrete pole lifting is uniformly
bounded on a common compact pole ball times any fixed spatial compact set. -/
theorem localLogLifting_compact_joint_jet (ξ₀ : V) {d : ℝ} (hd : 0 < d)
    {K : Set V} (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ ∈ closedBall ξ₀ (d/16), ∀ x ∈ K,
      ‖iteratedFDeriv ℝ n (localLogLifting ξ₀ d hd) (ξ,x)‖ ≤ C := by
  have hc : ContinuousOn (iteratedFDeriv ℝ n (localLogLifting ξ₀ d hd))
      (closedBall ξ₀ (d/16) ×ˢ K) := by
    intro z hz
    have hsmall : z.1 ∈ ball ξ₀ (d/8) := by
      have ht := mem_closedBall.mp hz.1
      apply mem_ball.mpr
      linarith
    have hF : ContDiffAt ℝ n (localLogLifting ξ₀ d hd) z := by
      exact_mod_cast localLogLifting_contDiffAt ξ₀ hd hsmall (n : ℕ∞)
    exact (hF.continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  obtain ⟨B,hB⟩ := ((isCompact_closedBall ξ₀ (d/16)).prod hK).exists_bound_of_continuousOn hc
  refine ⟨max B 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro ξ hξ x hx
  exact (hB (ξ,x) ⟨hξ,hx⟩).trans (le_max_left _ _)

end RadialPower.MatchingGreen
