import CorrectionWeakLocalC1
import CorrectionWeakPoissonTranslation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.TransportCorrection
open ProjectedLinear ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A fixed-radius estimate for the same actual weak solution, uniform in
the ball center and obtained without any input gradient bound. -/
theorem weak_poisson_fixed_ball_C1 {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Set E}, IsOpen Ω → Bornology.IsBounded Ω →
      ∀ (u f : E → ℝ), Continuous u → ContinuousOn f Ω →
      IsH01Poisson Ω f u → ∀ c : E, ball c R ⊆ Ω →
      ∀ M : ℝ, 0 ≤ M → (∀ x ∈ ball c R, |u x| ≤ M) →
      (∀ x ∈ ball c R, |f x| ≤ M) →
      ContDiffAt ℝ 1 u c ∧ |u c| + ‖fderiv ℝ u c‖ ≤ C*M := by
  obtain ⟨C,hC,hlocal⟩ := weak_poisson_local_C1_bound hR
  refine ⟨C,hC,?_⟩
  intro Ω hΩ hb u f hu hf hPoisson c hball M hM hub hfb
  have hshift (y : E) (hy : y ∈ ball (0:E) R) : c+y ∈ ball c R := by
    simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hy
  have hfc : ContinuousOn (fun y:E => f (c+y)) (ball (0:E) R) :=
    hf.comp (continuous_const.add continuous_id).continuousOn
      (fun y hy => hball (hshift y hy))
  have h0 := hlocal (fun y => u (c+y)) (fun y => f (c+y))
    (hu.comp (continuous_const.add continuous_id))
    (hfc.aestronglyMeasurable measurableSet_ball) M hM
    (by
      filter_upwards [self_mem_ae_restrict measurableSet_ball] with y hy
      exact hfb (c+y) (hshift y hy))
    (fun y hy => hub (c+y) (hshift y hy))
    (fun φ hφ => weak_poisson_translated_test hΩ hb hPoisson c R hball hφ)
    0 (by simp only [mem_closedBall,dist_self]; positivity)
  have hc : ContDiffAt ℝ 1 u c := by
    have hh : ContDiffAt ℝ 1 (fun y:E => u (c+y)) (-c+c) := by
      simpa only [neg_add_cancel] using h0.1
    have hback := hh.comp c ((contDiff_const.add contDiff_id).contDiffAt)
    simpa only [Function.comp_def,add_neg_cancel_left] using hback
  refine ⟨hc,?_⟩
  simpa only [fderiv_comp_add_left,add_zero] using h0.2

end RadialPower.TransportCorrection
