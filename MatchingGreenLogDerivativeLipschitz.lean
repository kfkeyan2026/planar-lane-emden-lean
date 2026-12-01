import MatchingGreenJointJetBound
import MatchingGreenPoleSliceJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.MatchingGreen
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Uniform pole Lipschitz control of the actual full derivative of the
concrete logarithmic lifting, on any fixed compact spatial set. -/
theorem localLogLifting_fderiv_pole_lipschitz (ξ₀ : V) {d : ℝ} (hd : 0 < d)
    {K : Set V} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ ∈ ball ξ₀ (d/16), ∀ η ∈ ball ξ₀ (d/16), ∀ x ∈ K,
      ‖fderiv ℝ (localLogLifting ξ₀ d hd) (η,x)-
        fderiv ℝ (localLogLifting ξ₀ d hd) (ξ,x)‖ ≤ C*‖η-ξ‖ := by
  obtain ⟨C,hC,hb⟩ := localLogLifting_compact_joint_jet ξ₀ hd hK 2
  refine ⟨C,hC,?_⟩
  intro ξ hξ η hη x hx
  have hsmall {q : V} (hq : q ∈ ball ξ₀ (d/16)) : q ∈ ball ξ₀ (d/8) :=
    Metric.ball_subset_ball (by linarith) hq
  have hJ (q : V) (hq : q ∈ ball ξ₀ (d/16)) :
      ContDiffAt ℝ 1 (fderiv ℝ (localLogLifting ξ₀ d hd)) (q,x) :=
    (localLogLifting_contDiffAt ξ₀ hd (z := (q,x)) (hsmall hq) 2).fderiv_right (by norm_num)
  apply (convex_ball ξ₀ (d/16)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) _ _ hξ hη
  · intro q hq
    exact ((hJ q hq).comp q (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  · intro q hq
    rw [← norm_iteratedFDeriv_one]
    have he := norm_pole_slice_jet_le 1 (hJ q hq)
    rw [norm_iteratedFDeriv_fderiv] at he
    exact he.trans (hb q (ball_subset_closedBall hq) x hx)

end RadialPower.MatchingGreen
