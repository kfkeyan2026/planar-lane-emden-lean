import MatchingGreenSpatialGradientMap
import MatchingGreenSpatialDataContinuity
import MatchingGreenLogDifferential

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Set V} [CompactSpace (closure Ω)]

theorem localLogDataFamily_uniform_four_difference (ξ₀ : V) {d : ℝ} (hd : 0 < d)
    {K : Set V} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ ∈ ball ξ₀ (d/16), ∀ η ∈ ball ξ₀ (d/16),
      ∀ x ∈ K, ∀ n : ℕ, n ≤ 4 →
      ‖iteratedFDeriv ℝ n ((localLogDataFamily ξ₀ hd ξ-localLogDataFamily ξ₀ hd η : liftingData) : V → ℝ) x‖ ≤
        C*‖ξ-η‖ := by
  have hall : ∀ n : Fin 5, ∃ C : ℝ, 0 < C ∧ ∀ ξ ∈ ball ξ₀ (d/16),
      ∀ η ∈ ball ξ₀ (d/16), ∀ x ∈ K,
      ‖iteratedFDeriv ℝ n.val (fun y => localLogLifting ξ₀ d hd (ξ,y)) x-
        iteratedFDeriv ℝ n.val (fun y => localLogLifting ξ₀ d hd (η,y)) x‖ ≤ C*‖ξ-η‖ :=
    fun n => localLogLifting_spatial_jet_lipschitz ξ₀ hd hK n.val
  choose C hC hb using hall
  refine ⟨∑ n, C n, Finset.sum_pos (fun n _ => hC n) (by simp),?_⟩
  intro ξ hξ η hη x hx n hn
  have hξ8 : ξ ∈ ball ξ₀ (d/8) := Metric.ball_subset_ball (by linarith) hξ
  have hη8 : η ∈ ball ξ₀ (d/8) := Metric.ball_subset_ball (by linarith) hη
  have heξ : (localLogDataFamily ξ₀ hd ξ : V → ℝ) = fun y => localLogLifting ξ₀ d hd (ξ,y) :=
    funext (localLogDataFamily_apply ξ₀ hd hξ8)
  have heη : (localLogDataFamily ξ₀ hd η : V → ℝ) = fun y => localLogLifting ξ₀ d hd (η,y) :=
    funext (localLogDataFamily_apply ξ₀ hd hη8)
  have hn4 : (n : ℕ∞ω) ≤ 4 := by exact_mod_cast hn
  have hf : ContDiff ℝ 4 (localLogDataFamily ξ₀ hd ξ : V → ℝ) :=
    (localLogDataFamily ξ₀ hd ξ).property
  have hg : ContDiff ℝ 4 (localLogDataFamily ξ₀ hd η : V → ℝ) :=
    (localLogDataFamily ξ₀ hd η).property
  change ‖iteratedFDeriv ℝ n ((localLogDataFamily ξ₀ hd ξ : V → ℝ)-
    (localLogDataFamily ξ₀ hd η : V → ℝ)) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((hf.of_le hn4).contDiffAt) ((hg.of_le hn4).contDiffAt),heξ,heη]
  exact (hb ⟨n,by omega⟩ ξ hξ η hη x hx).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ _))
      (norm_nonneg _))

/-- Genuine spatial gradients vary continuously in the pole in the uniform
norm on the whole original closure, using actual C4 boundary-data differences. -/
theorem localLogHarmonicGradient_continuousOn
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (ξ₀ : V) {d : ℝ} (hd : 0 < d) :
    ContinuousOn (fun ξ => liftingGradientMap hΩ hΩb hgraph (localLogDataFamily ξ₀ hd ξ))
      (ball ξ₀ (d/16)) := by
  obtain ⟨K,hK,A,hA,hb⟩ := liftingGradientMap_uniform_norm hΩ hΩb hgraph
  obtain ⟨B,hB,hdata⟩ := localLogDataFamily_uniform_four_difference ξ₀ hd hK
  have hLip : LipschitzOnWith ⟨A*B,mul_nonneg hA.le hB.le⟩
      (fun ξ => liftingGradientMap hΩ hΩb hgraph (localLogDataFamily ξ₀ hd ξ))
      (ball ξ₀ (d/16)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro ξ hξ η hη
    have hnorm := hb (localLogDataFamily ξ₀ hd ξ-localLogDataFamily ξ₀ hd η) (B*‖ξ-η‖)
      (mul_nonneg hB.le (norm_nonneg _)) (hdata ξ hξ η hη)
    rw [liftingGradientMap_sub] at hnorm
    rw [dist_eq_norm ξ η]
    apply (ContinuousMap.dist_le (mul_nonneg (mul_nonneg hA.le hB.le) (norm_nonneg _))).mpr
    intro x
    rw [dist_eq_norm]
    exact (ContinuousMap.norm_coe_le_norm
      (liftingGradientMap hΩ hΩb hgraph (localLogDataFamily ξ₀ hd ξ)-
        liftingGradientMap hΩ hΩb hgraph (localLogDataFamily ξ₀ hd η)) x).trans
      (by simpa only [mul_assoc] using hnorm)
  exact hLip.continuousOn

end RadialPower.MatchingGreen



