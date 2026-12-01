import MatchingGreenLogDifferential
import MatchingGreenPoleSliceJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.MatchingGreen
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Actual compactness of the boundary gives a common second-order pole
Taylor bound for the concrete fixed-cutoff logarithmic data. -/
theorem localLogLifting_boundary_quadratic {Ω : Set V}
    (hΩb : Bornology.IsBounded Ω) (ξ₀ : V) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ ∈ ball ξ₀ (d/16), ∀ η ∈ ball ξ₀ (d/16),
      ∀ x ∈ frontier Ω,
        ‖localLogLifting ξ₀ d hd (η,x)-localLogLifting ξ₀ d hd (ξ,x)-
          fderiv ℝ (localLogLifting ξ₀ d hd) (ξ,x) (η-ξ,0)‖ ≤ C*‖η-ξ‖^2 := by
  have hboundary : IsCompact (frontier Ω) :=
    hΩb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hsmall {ξ : V} (hξ : ξ ∈ closedBall ξ₀ (d/16)) : ξ ∈ ball ξ₀ (d/8) := by
    have ht := mem_closedBall.mp hξ
    apply mem_ball.mpr
    linarith
  have hcont : ContinuousOn (iteratedFDeriv ℝ 2 (localLogLifting ξ₀ d hd))
      (closedBall ξ₀ (d/16) ×ˢ frontier Ω) := by
    intro z hz
    exact ((localLogLifting_contDiffAt ξ₀ hd (hsmall hz.1) 2).continuousAt_iteratedFDeriv
      (by norm_num : (2 : ℕ) ≤ (2 : ℕ∞ω))).continuousWithinAt
  obtain ⟨B,hB⟩ := ((isCompact_closedBall ξ₀ (d/16)).prod hboundary).exists_bound_of_continuousOn hcont
  let C : ℝ := max B 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro ξ hξ η hη x hx
  have hf : ContDiffOn ℝ 2 (fun q => localLogLifting ξ₀ d hd (q,x)) (ball ξ₀ (d/16)) := by
    intro q hq
    exact ((localLogLifting_contDiffAt ξ₀ hd (z := (q,x))
      (hsmall (ball_subset_closedBall hq)) 2).comp q
        (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  have hbound : ∀ q ∈ ball ξ₀ (d/16),
      ‖iteratedFDeriv ℝ 2 (fun z => localLogLifting ξ₀ d hd (z,x)) q‖ ≤ C := by
    intro q hq
    exact (norm_pole_slice_jet_le 2
      (localLogLifting_contDiffAt ξ₀ hd (z := (q,x)) (hsmall (ball_subset_closedBall hq)) 2)).trans
      ((hB (q,x) ⟨ball_subset_closedBall hq,hx⟩).trans (le_max_left _ _))
  have ht := norm_first_remainder_of_second_bound isOpen_ball (convex_ball ξ₀ (d/16))
    hf hC.le hbound hξ hη
  have hF := (localLogLifting_contDiffAt ξ₀ hd (z := (ξ,x))
    (hsmall (ball_subset_closedBall hξ)) 2).differentiableAt (by norm_num)
  have hin : HasFDerivAt (fun q : V => (q,x)) (ContinuousLinearMap.inl ℝ V V) ξ :=
    (hasFDerivAt_id ξ).prodMk (hasFDerivAt_const x ξ)
  have he := hF.hasFDerivAt.comp ξ hin
  have heq : fderiv ℝ (fun q => localLogLifting ξ₀ d hd (q,x)) ξ =
      (fderiv ℝ (localLogLifting ξ₀ d hd) (ξ,x)).comp (ContinuousLinearMap.inl ℝ V V) := he.fderiv
  simpa only [heq,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply] using ht

end RadialPower.MatchingGreen
