import Mathlib

set_option autoImplicit false

noncomputable section

namespace RadialPower.SignedGreen

open Set Filter MeasureTheory Metric
open scoped Topology

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem signedGreenRieszTranslate
    (b R : ℝ) (hb : 0 < b) (hb2 : b < 2) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ x : Plane, ‖x‖ ≤ R →
        IntegrableOn (fun y : Plane => ‖x - y‖ ^ (-b))
          (closedBall (0 : Plane) R) ∧
        (∫ y in closedBall (0 : Plane) R, ‖x - y‖ ^ (-b)) ≤ C := by
  let k : Plane → ℝ := fun z => ‖z‖ ^ (-b)
  let B : Set Plane := ball 0 (2 * R + 1)
  let F : Plane → ℝ := B.indicator k
  have hdim : Module.finrank ℝ Plane = 2 := by
    simp [Plane]
  have hd : 1 ≤ Module.finrank ℝ Plane := by
    simp [hdim]
  have hk_meas : AEStronglyMeasurable k volume := by
    dsimp [k]
    exact (measurable_norm.pow_const (-b)).aestronglyMeasurable
  have hk_nonneg : ∀ z : Plane, 0 ≤ k z := by
    intro z
    exact Real.rpow_nonneg (norm_nonneg z) (-b)
  have hk_int : IntegrableOn k B := by
    apply integrableOn_ball_of_norm_le_rpow hd (C := 1) (α := b)
    · simpa [hdim] using hb2
    · exact Eventually.of_forall fun z => by
        change |k z| ≤ 1 * k z
        rw [abs_of_nonneg (hk_nonneg z), one_mul]
    · exact hk_meas
  have hB : MeasurableSet B := measurableSet_ball
  have hF_int : Integrable F volume :=
    (integrable_indicator_iff hB).2 hk_int
  have hF_nonneg : ∀ z : Plane, 0 ≤ F z := by
    intro z
    exact indicator_nonneg (fun w _ => hk_nonneg w) z
  have hF_integral : 0 ≤ ∫ z : Plane, F z := integral_nonneg hF_nonneg
  refine ⟨(∫ z : Plane, F z) + 1, ?_, ?_⟩
  · have hpositive : 0 < b * R := mul_pos hb hR
    linarith [hpositive]
  intro x hx
  let e : MeasurableEquiv Plane Plane :=
    { toEquiv :=
        { toFun := fun y => x - y
          invFun := fun y => x - y
          left_inv := by intro y; simp
          right_inv := by intro y; simp }
      measurable_toFun := by
        change Measurable (fun y : Plane => x - y)
        fun_prop
      measurable_invFun := by
        change Measurable (fun y : Plane => x - y)
        fun_prop }
  have he : MeasurePreserving e volume volume := by
    change MeasurePreserving (fun y : Plane => x - y) volume volume
    exact volume.measurePreserving_sub_left x
  have hcomp : Integrable (fun y : Plane => F (x - y)) volume := by
    exact (he.integrable_comp_emb e.measurableEmbedding).mpr hF_int
  have hinside :
      ∀ y ∈ closedBall (0 : Plane) R, x - y ∈ B := by
    intro y hy
    have hy' : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp hy
    have hnorm : ‖x - y‖ ≤ 2 * R :=
      (norm_sub_le x y).trans (by linarith)
    exact mem_ball_zero_iff.mpr (by linarith)
  have heq :
      ∀ y ∈ closedBall (0 : Plane) R,
        F (x - y) = ‖x - y‖ ^ (-b) := by
    intro y hy
    exact indicator_of_mem (hinside y hy) k
  have htarget :
      IntegrableOn (fun y : Plane => ‖x - y‖ ^ (-b))
        (closedBall (0 : Plane) R) :=
    hcomp.integrableOn.congr_fun heq measurableSet_closedBall
  refine ⟨htarget, ?_⟩
  have htarget_indicator :
      Integrable
        ((closedBall (0 : Plane) R).indicator
          (fun y : Plane => ‖x - y‖ ^ (-b))) volume :=
    (integrable_indicator_iff measurableSet_closedBall).2 htarget
  have hcomparison :
      (∫ y in closedBall (0 : Plane) R, ‖x - y‖ ^ (-b)) ≤
        ∫ y : Plane, F (x - y) := by
    rw [← integral_indicator measurableSet_closedBall]
    apply integral_mono_ae htarget_indicator hcomp
    exact Eventually.of_forall fun y => by
      by_cases hy : y ∈ closedBall (0 : Plane) R
      · rw [indicator_of_mem hy, ← heq y hy]
      · rw [indicator_of_notMem hy]
        exact hF_nonneg (x - y)
  have hintegral :
      (∫ y : Plane, F (x - y)) = ∫ z : Plane, F z :=
    he.integral_comp e.measurableEmbedding F
  rw [hintegral] at hcomparison
  linarith

end RadialPower.SignedGreen
