import MatchingShiftedC1
import FiniteExpansionSameIntervalCoefficients
import ProjectionParameterShift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology ContDiff
namespace RadialPower.Matching

/-- The actual entire coefficient second derivative and actual corrector
first derivatives share a bound on the same fixed shooting interval. -/
theorem shifted_coefficient_compact_derivative_bounds {k₀ k₁ m l u : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀) :
    ∃ B : ℝ,0<B ∧
      (∀ s∈Icc l u, ‖deriv (deriv (entireCoefficientMap globalSolution)) s‖≤B) ∧
      (∀ κ∈Icc k₀ k₁,∀ s∈Icc l u,
        ‖deriv (correctorMomentFamily globalSolution κ) s‖≤B) := by
  have hc : ContinuousOn (fun s=>deriv (deriv (entireCoefficientMap globalSolution)) s)
      (Icc l u) := by
    intro s hs
    exact (((entireCoefficientMap_contDiffAt globalSolution (hJ.finite hs) 2).derivWithin
      (m := 1) (by norm_num)).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨Bf,hBf⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨Bg,hBg,hgg⟩ := correctorMomentFamily_C1_bound_compact globalSolution
    (K := Icc k₀ k₁ ×ˢ Icc l u) (isCompact_Icc.prod isCompact_Icc)
    (fun p hp=>⟨hk₀.trans_le hp.1.1,hJ.finite hp.2⟩)
  refine ⟨|Bf|+Bg+1,by positivity,?_,?_⟩
  · intro s hs
    exact (hBf s hs).trans (by linarith [le_abs_self Bf])
  · intro κ hκ s hs
    have hh := hgg (κ,s) ⟨hκ,hs⟩
    have hn := norm_nonneg (correctorMomentFamily globalSolution κ s)
    dsimp only at hh
    linarith [abs_nonneg Bf]

end RadialPower.Matching
