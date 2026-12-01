import LinearCoreLogBall

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set Filter Metric MeasureTheory
open RadialPower.ProjectedLinear

namespace RadialPower.LocalDefects

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem log_moment_truncation_bound
    {f : E → ℝ} {R K L C M : ℝ}
    (hK : 1 ≤ K) (_hR : 1 ≤ R) (hL : 0 ≤ L)
    (hlogR : Real.log R ≤ 2 * L) (hC : 0 ≤ C) (_hM : 0 ≤ M)
    (_hfm : Measurable f) (hfn : ∀ x, 0 ≤ f x)
    (hfi : IntegrableOn f (ball (0 : E) R))
    (hlogi : IntegrableOn
      (fun x : E => |Real.log ‖x‖| * f x) (ball 0 R))
    (hcore : ∀ x ∈ ball (0 : E) 1, f x ≤ C)
    (hmass : (∫ x in ball (0 : E) R, f x) ≤ M) :
    (∫ x in ball (0 : E) R, |Real.log ‖x‖| * f x) ≤
      C * (∫ x in ball (0 : E) 1, |Real.log ‖x‖|) +
        Real.log K * M +
        2 * L * (∫ x in {x : E | K < ‖x‖ ∧ ‖x‖ < R}, f x) := by
  let g : E → ℝ :=
    (ball (0 : E) 1).indicator (fun x : E => |Real.log ‖x‖|)
  let T : Set E := {x : E | K < ‖x‖}
  let t : E → ℝ := T.indicator f
  have hT : MeasurableSet T := by
    exact (isOpen_lt continuous_const continuous_norm).measurableSet
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have htwoL : 0 ≤ 2 * L := mul_nonneg (by norm_num) hL
  have hlogone :
      IntegrableOn (fun x : E => |Real.log ‖x‖|) (ball (0 : E) 1) := by
    simpa only [sub_zero] using
      (log_norm_ball_integrable_bound (D := 1) (by norm_num) (0 : E)).1
  have hg : Integrable g := by
    exact hlogone.integrable_indicator measurableSet_ball
  have ht : IntegrableOn t (ball (0 : E) R) := by
    exact hfi.indicator hT
  have hA : IntegrableOn (fun x => C * g x) (ball (0 : E) R) :=
    (hg.const_mul C).integrableOn
  have hB : IntegrableOn (fun x => Real.log K * f x) (ball (0 : E) R) :=
    hfi.const_mul (Real.log K)
  have hD : IntegrableOn (fun x => 2 * L * t x) (ball (0 : E) R) :=
    ht.const_mul (2 * L)
  have hp :
      ∀ x ∈ ball (0 : E) R,
        |Real.log ‖x‖| * f x ≤
          C * g x + Real.log K * f x + 2 * L * t x := by
    intro x hx
    have hxR : ‖x‖ < R := by
      simpa only [mem_ball, dist_zero_right] using hx
    have hKf : 0 ≤ Real.log K * f x :=
      mul_nonneg hlogK (hfn x)
    by_cases hxone : x ∈ ball (0 : E) 1
    · have hcf :
          |Real.log ‖x‖| * f x ≤ C * |Real.log ‖x‖| := by
        calc
          _ ≤ |Real.log ‖x‖| * C :=
            mul_le_mul_of_nonneg_left (hcore x hxone) (abs_nonneg _)
          _ = _ := mul_comm _ _
      have htzero : t x = 0 := by
        have hxnorm : ‖x‖ < 1 := by
          simpa only [mem_ball, dist_zero_right] using hxone
        have hxT : x ∉ T := by
          change ¬ K < ‖x‖
          linarith
        exact Set.indicator_of_notMem hxT f
      simpa only [g, Set.indicator_of_mem hxone, htzero, mul_zero,
        add_zero] using hcf.trans (le_add_of_nonneg_right hKf)
    · have hxnorm : 1 ≤ ‖x‖ := by
        have : ¬ ‖x‖ < 1 := by
          simpa only [mem_ball, dist_zero_right] using hxone
        exact le_of_not_gt this
      have hxpos : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hxnorm
      have habs : |Real.log ‖x‖| = Real.log ‖x‖ :=
        abs_of_nonneg (Real.log_nonneg hxnorm)
      have hgzero : g x = 0 := Set.indicator_of_notMem hxone _
      by_cases hxT : x ∈ T
      · have htf : t x = f x := Set.indicator_of_mem hxT f
        have hlog : Real.log ‖x‖ ≤ 2 * L :=
          (Real.log_le_log hxpos hxR.le).trans hlogR
        have hbound :
            |Real.log ‖x‖| * f x ≤ 2 * L * f x := by
          rw [habs]
          exact mul_le_mul_of_nonneg_right hlog (hfn x)
        simpa only [hgzero, htf, mul_zero, zero_add] using
          hbound.trans (le_add_of_nonneg_left hKf)
      · have htf : t x = 0 := Set.indicator_of_notMem hxT f
        have hxK : ‖x‖ ≤ K := by
          exact le_of_not_gt hxT
        have hbound :
            |Real.log ‖x‖| * f x ≤ Real.log K * f x := by
          rw [habs]
          exact mul_le_mul_of_nonneg_right
            (Real.log_le_log hxpos hxK) (hfn x)
        simpa only [hgzero, htf, mul_zero, zero_add, add_zero] using hbound
  have hcoreIntegral :
      (∫ x in ball (0 : E) R, C * g x) ≤
        C * (∫ x in ball (0 : E) 1, |Real.log ‖x‖|) := by
    have hgnonneg : ∀ x, 0 ≤ C * g x := by
      intro x
      apply mul_nonneg hC
      by_cases hx : x ∈ ball (0 : E) 1
      · simpa only [g, Set.indicator_of_mem hx] using
          abs_nonneg (Real.log ‖x‖)
      · simp only [g, Set.indicator_of_notMem hx]
        exact le_refl 0
    calc
      _ ≤ ∫ x : E, C * g x :=
        setIntegral_le_integral (hg.const_mul C) (ae_of_all _ hgnonneg)
      _ = _ := by
        rw [integral_const_mul]
        congr 1
        exact integral_indicator measurableSet_ball
  have htail :
      (∫ x in ball (0 : E) R, t x) =
        ∫ x in {x : E | K < ‖x‖ ∧ ‖x‖ < R}, f x := by
    change (∫ x in ball (0 : E) R, T.indicator f x) = _
    rw [integral_indicator hT, Measure.restrict_restrict hT]
    have hsets :
        T ∩ ball (0 : E) R = {x : E | K < ‖x‖ ∧ ‖x‖ < R} := by
      ext x
      simp only [T, mem_inter_iff, Set.mem_ofPred_eq, mem_ball, dist_zero_right]
    rw [hsets]
  calc
    _ ≤ ∫ x in ball (0 : E) R,
        (C * g x + Real.log K * f x) + 2 * L * t x := by
      apply integral_mono_ae hlogi ((hA.add hB).add hD)
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hp x hx
    _ = (∫ x in ball (0 : E) R, C * g x) +
        Real.log K * (∫ x in ball (0 : E) R, f x) +
        2 * L * (∫ x in ball (0 : E) R, t x) := by
      have houter := integral_add (hA.add hB) hD
      simp only [Pi.add_apply] at houter
      have hinner := integral_add hA hB
      rw [houter, hinner]
      simp only [integral_const_mul]
    _ ≤ _ := by
      rw [htail]
      exact add_le_add
        (add_le_add hcoreIntegral
          (mul_le_mul_of_nonneg_left hmass hlogK))
        (le_refl _)

end RadialPower.LocalDefects
