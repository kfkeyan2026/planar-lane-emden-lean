import MatchingGreenSpatialParameterJets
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

/-- Actual spatial jets of the fixed logarithmic data vary Lipschitz
continuously with the pole, uniformly on any fixed spatial compact set. -/
theorem localLogLifting_spatial_jet_lipschitz (ξ₀ : V) {d : ℝ} (hd : 0 < d)
    {K : Set V} (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ ∈ ball ξ₀ (d/16), ∀ η ∈ ball ξ₀ (d/16), ∀ x ∈ K,
      ‖iteratedFDeriv ℝ n (fun y => localLogLifting ξ₀ d hd (ξ,y)) x-
        iteratedFDeriv ℝ n (fun y => localLogLifting ξ₀ d hd (η,y)) x‖ ≤ C*‖ξ-η‖ := by
  have hF : ContDiffOn ℝ (n+2 : ℕ) (localLogLifting ξ₀ d hd) (ball ξ₀ (d/8) ×ˢ univ) := by
    exact_mod_cast localLogLifting_contDiffOn ξ₀ hd ((n+2 : ℕ) : ℕ∞)
  have hsmall : closedBall ξ₀ (d/16) ⊆ ball ξ₀ (d/8) := by
    intro q hq
    have ht := mem_closedBall.mp hq
    apply mem_ball.mpr
    linarith
  obtain ⟨C,hC,hb⟩ := spatial_iteratedFDeriv_uniform_two_jets isOpen_ball
    (isCompact_closedBall ξ₀ (d/16)) hK hsmall n hF
  let S : V × V → V [×n]→L[ℝ] ℝ :=
    fun z => iteratedFDeriv ℝ n (fun y => localLogLifting ξ₀ d hd (z.1,y)) z.2
  have hS : ContDiffOn ℝ 2 S (ball ξ₀ (d/8) ×ˢ univ) := by
    apply spatial_iteratedFDeriv_contDiffOn isOpen_ball 2 n
    simpa only [Nat.add_comm] using hF
  refine ⟨C,hC,?_⟩
  intro ξ hξ η hη x hx
  have hJ (q : V) (hq : q ∈ ball ξ₀ (d/16)) : ContDiffAt ℝ 1 S (q,x) :=
    ((hS (q,x) ⟨hsmall (ball_subset_closedBall hq),mem_univ x⟩).contDiffAt
      ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hsmall (ball_subset_closedBall hq),mem_univ x⟩)).of_le
        (by norm_num)
  apply (convex_ball ξ₀ (d/16)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) _ _ hη hξ
  · intro q hq
    exact ((hJ q hq).comp q (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  · intro q hq
    rw [← norm_iteratedFDeriv_one]
    exact (norm_pole_slice_jet_le 1 (hJ q hq)).trans
      (hb (q,x) ⟨ball_subset_closedBall hq,hx⟩ 1 (by omega))

end RadialPower.MatchingGreen
