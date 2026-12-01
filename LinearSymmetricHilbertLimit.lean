import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set
open scoped Topology

namespace RadialPower.ProjectedLinear

noncomputable def symmetricHilbertIntegral (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), (f (x + t) - f (x - t)) / t

noncomputable def regularizedSymmetricHilbert
    (f : ℝ → ℝ) (y x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ),
    (f (x + t) - f (x - t)) * t / (t ^ 2 + y ^ 2)

private theorem quotient_measurable
    {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    Measurable (fun t : ℝ => (f (x + t) - f (x - t)) / t) := by
  exact
    ((hf.comp (continuous_const.add continuous_id)).measurable.sub
      (hf.comp (continuous_const.sub continuous_id)).measurable).div
      measurable_id

private theorem regularized_measurable
    {f : ℝ → ℝ} (hf : Continuous f) (y x : ℝ) :
    Measurable
      (fun t : ℝ =>
        (f (x + t) - f (x - t)) * t / (t ^ 2 + y ^ 2)) := by
  exact
    (((hf.comp (continuous_const.add continuous_id)).measurable.sub
      (hf.comp (continuous_const.sub continuous_id)).measurable).mul
      measurable_id).div
      ((measurable_id.pow_const 2).add measurable_const)

private theorem regularized_norm_le_quotient
    (f : ℝ → ℝ) (y x t : ℝ) (ht : 0 < t) :
    ‖(f (x + t) - f (x - t)) * t / (t ^ 2 + y ^ 2)‖ ≤
      ‖(f (x + t) - f (x - t)) / t‖ := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hd : 0 < t ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg y]
  have hfactor :
      (f (x + t) - f (x - t)) * t / (t ^ 2 + y ^ 2) =
        ((f (x + t) - f (x - t)) / t) *
          (t ^ 2 / (t ^ 2 + y ^ 2)) := by
    field_simp
  have hnonneg : 0 ≤ t ^ 2 / (t ^ 2 + y ^ 2) :=
    div_nonneg (sq_nonneg t) hd.le
  have hle : t ^ 2 / (t ^ 2 + y ^ 2) ≤ 1 := by
    apply (div_le_iff₀ hd).2
    nlinarith [sq_nonneg y]
  rw [hfactor]
  simp only [norm_mul, Real.norm_eq_abs]
  rw [abs_of_nonneg hnonneg]
  exact mul_le_of_le_one_right (abs_nonneg _) hle

theorem symmetricHilbert_integrableOn
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (x : ℝ) :
    IntegrableOn
      (fun t : ℝ => (f (x + t) - f (x - t)) / t)
      (Set.Ioi (0 : ℝ)) := by
  have hderiv : Continuous (deriv f) :=
    hf.continuous_deriv (by norm_num)
  obtain ⟨B, hB⟩ :=
    hderiv.bounded_above_of_compact_support hfc.deriv
  have hB0 : 0 ≤ B := (norm_nonneg (deriv f 0)).trans (hB 0)
  obtain ⟨A, hA0, hA⟩ :=
    hfc.isBounded.subset_ball_lt 0 (0 : ℝ)
  let R : ℝ := A + |x| + 1
  have hR0 : 0 ≤ R := by
    dsimp [R]
    positivity
  have hquotient :
      ∀ t : ℝ, 0 < t →
        ‖(f (x + t) - f (x - t)) / t‖ ≤ 2 * B := by
    intro t ht
    have hmv :
        ‖f (x + t) - f (x - t)‖ ≤
          B * ‖(x + t) - (x - t)‖ := by
      exact Convex.norm_image_sub_le_of_norm_deriv_le
        (fun z _ => (hf.differentiable (by norm_num)).differentiableAt)
        (fun z _ => hB z)
        convex_univ (mem_univ (x - t)) (mem_univ (x + t))
    have hdist : ‖(x + t) - (x - t)‖ = 2 * t := by
      rw [Real.norm_eq_abs]
      have heq : (x + t) - (x - t) = 2 * t := by ring
      rw [heq, abs_of_pos (by positivity)]
    rw [hdist] at hmv
    simp only [Real.norm_eq_abs] at hmv
    simp only [norm_div, Real.norm_eq_abs]
    rw [abs_of_pos ht]
    apply (div_le_iff₀ ht).2
    nlinarith
  have htail :
      ∀ t : ℝ, R < t →
        (f (x + t) - f (x - t)) / t = 0 := by
    intro t ht
    have hx_upper : x ≤ |x| := le_abs_self x
    have hx_lower : -|x| ≤ x := neg_abs_le x
    have hplus : A < x + t := by
      dsimp [R] at ht
      linarith
    have hminus : x - t < -A := by
      dsimp [R] at ht
      linarith
    have hp : x + t ∉ tsupport f := by
      intro hs
      have hb : |x + t| < A := by
        simpa [Metric.mem_ball, Real.dist_eq] using hA hs
      have hh := le_abs_self (x + t)
      linarith
    have hm : x - t ∉ tsupport f := by
      intro hs
      have hb : |x - t| < A := by
        simpa [Metric.mem_ball, Real.dist_eq] using hA hs
      have hh := neg_abs_le (x - t)
      linarith
    rw [image_eq_zero_of_notMem_tsupport hp,
      image_eq_zero_of_notMem_tsupport hm]
    simp
  have hc :
      IntegrableOn (fun _ : ℝ => (2 * B : ℝ)) (Set.Icc 0 R) :=
    continuous_const.integrableOn_Icc
  have hind :
      Integrable
        ((Set.Icc 0 R).indicator (fun _ : ℝ => (2 * B : ℝ))) := by
    exact (integrable_indicator_iff measurableSet_Icc).2 hc
  apply hind.restrict.mono'
    (quotient_measurable hf.continuous x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  change ‖(f (x + t) - f (x - t)) / t‖ ≤
    (Set.Icc 0 R).indicator (fun _ : ℝ => (2 * B : ℝ)) t
  by_cases htR : t ≤ R
  · rw [Set.indicator_of_mem
      (show t ∈ Set.Icc 0 R from ⟨ht0.le, htR⟩)]
    exact hquotient t ht0
  · have ht_not_mem : t ∉ Set.Icc 0 R := by
      intro hs
      exact htR hs.2
    rw [Set.indicator_of_notMem ht_not_mem]
    rw [htail t (lt_of_not_ge htR)]
    simp

theorem regularizedSymmetricHilbert_integrableOn
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (x y : ℝ) (_hy : 0 < y) :
    IntegrableOn
      (fun t : ℝ =>
        (f (x + t) - f (x - t)) * t / (t ^ 2 + y ^ 2))
      (Set.Ioi (0 : ℝ)) := by
  apply (symmetricHilbert_integrableOn hf hfc x).norm.mono'
    (regularized_measurable hf.continuous y x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact regularized_norm_le_quotient f y x t ht

private theorem regularized_pointwise_tendsto
    (f : ℝ → ℝ) (x t : ℝ) (ht : 0 < t) :
    Tendsto
      (fun y : ℝ =>
        (f (x + t) - f (x - t)) * t / (t ^ 2 + y ^ 2))
      (nhdsWithin 0 (Set.Ioi (0 : ℝ)))
      (𝓝 ((f (x + t) - f (x - t)) / t)) := by
  have hd : t ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by
    nlinarith
  have hc :
      ContinuousAt
        (fun y : ℝ =>
          (f (x + t) - f (x - t)) * t / (t ^ 2 + y ^ 2))
        0 :=
    continuous_const.continuousAt.div
      (continuous_const.add (continuous_id.pow 2)).continuousAt hd
  have heq :
      (f (x + t) - f (x - t)) * t / (t ^ 2 + (0 : ℝ) ^ 2) =
        (f (x + t) - f (x - t)) / t := by
    have ht0 : t ≠ 0 := ne_of_gt ht
    field_simp
    ring
  simpa only [heq] using
    hc.tendsto.mono_left nhdsWithin_le_nhds

theorem regularizedSymmetricHilbert_tendsto
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (x : ℝ) :
    Tendsto
      (fun y : ℝ => regularizedSymmetricHilbert f y x)
      (nhdsWithin 0 (Set.Ioi (0 : ℝ)))
      (𝓝 (symmetricHilbertIntegral f x)) := by
  unfold regularizedSymmetricHilbert symmetricHilbertIntegral
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => ‖(f (x + t) - f (x - t)) / t‖)
  · exact Filter.Eventually.of_forall (fun y =>
      (regularized_measurable hf.continuous y x).aestronglyMeasurable)
  · apply Filter.Eventually.of_forall
    intro y
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact regularized_norm_le_quotient f y x t ht
  · exact (symmetricHilbert_integrableOn hf hfc x).norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact regularized_pointwise_tendsto f x t ht

end RadialPower.ProjectedLinear
