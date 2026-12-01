import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convolution
import Mathlib.Tactic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped ENNReal NNReal Convolution

namespace RadialPower.ProjectedLinear

noncomputable def poissonAverage (f : ℝ → ℝ) (y x : ℝ) : ℝ :=
  ∫ t : ℝ, (y / (Real.pi * (t ^ 2 + y ^ 2))) * f (x - t)

private noncomputable def realMul :
    ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.mul ℝ ℝ

private theorem compact_support_bound
    {f : ℝ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ, ∀ x : ℝ, ‖f x‖ ≤ C := by
  exact hf.bounded_above_of_compact_support hfc

private theorem compact_support_pow
    {f : ℝ → ℝ} (hfc : HasCompactSupport f)
    {m : ℕ} (hm : m ≠ 0) :
    HasCompactSupport (fun x => f x ^ m) := by
  change IsCompact (closure (Function.support f)) at hfc
  change IsCompact (closure (Function.support (fun x => f x ^ m)))
  apply hfc.of_isClosed_subset isClosed_closure
  apply closure_mono
  intro x hx
  change f x ≠ 0
  change f x ^ m ≠ 0 at hx
  intro h
  apply hx
  simp [h, hm]

private theorem probability_integrable_of_compact_support
    {f : ℝ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := compact_support_bound hf hfc
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)

theorem poissonAverage_eq_cauchy_convolution
    (f : ℝ → ℝ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    poissonAverage f y x =
      (ProbabilityTheory.cauchyPDFReal 0
        (⟨y, hy.le⟩ : ℝ≥0) ⋆[realMul, volume] f) x := by
  unfold poissonAverage convolution realMul
  congr 1
  funext t
  simp [ProbabilityTheory.cauchyPDFReal, div_eq_mul_inv,
    mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]
  change
    y * (f (x - t) * (Real.pi⁻¹ * (t ^ 2 + y ^ 2)⁻¹)) =
      f (x - t) * (Real.pi⁻¹ * (y * (t ^ 2 + y ^ 2)⁻¹))
  ring

theorem poissonAverage_even_power_contraction
    {f : ℝ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    {y : ℝ} (hy : 0 < y) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun x : ℝ => poissonAverage f y x ^ (2 * n)) ∧
      (∫ x : ℝ, poissonAverage f y x ^ (2 * n)) ≤
        ∫ x : ℝ, f x ^ (2 * n) := by
  let γ : ℝ≥0 := ⟨y, hy.le⟩
  let k : ℝ → ℝ := ProbabilityTheory.cauchyPDFReal 0 γ
  let μ : Measure ℝ := ProbabilityTheory.cauchyMeasure 0 γ
  let F : ℝ → ℝ := fun x => f x ^ (2 * n)
  have hγ : γ ≠ 0 := by
    intro h
    have hz : y = 0 := congrArg (fun a : ℝ≥0 => (a : ℝ)) h
    exact hy.ne' hz
  have hm : 2 * n ≠ 0 := by omega
  have he : Even (2 * n) := ⟨n, by omega⟩
  have hk : Integrable k :=
    ProbabilityTheory.integrable_cauchyPDFReal 0
  have hkmass : (∫ t : ℝ, k t) = 1 :=
    ProbabilityTheory.integral_cauchyPDFReal_eq_one 0 hγ
  have hkpos : ∀ t : ℝ, 0 < k t :=
    ProbabilityTheory.cauchyPDF_pos 0 hγ
  have hF : Continuous F := hf.pow (2 * n)
  have hFc : HasCompactSupport F := compact_support_pow hfc hm
  have hFi : Integrable F := hF.integrable_of_hasCompactSupport hFc
  have hconv : Integrable (k ⋆[realMul, volume] F) :=
    hk.integrable_convolution (L := realMul) hFi
  have hcontinuous : Continuous (poissonAverage f y) := by
    have h :=
      hfc.continuous_convolution_right
        (L := realMul) hk.locallyIntegrable hf
    exact h.congr (fun x =>
      (poissonAverage_eq_cauchy_convolution f hy x).symm)
  have hdensity (g : ℝ → ℝ) :
      (∫ t : ℝ, g t ∂μ) = ∫ t : ℝ, k t * g t := by
    change (∫ t : ℝ, g t ∂ProbabilityTheory.cauchyMeasure 0 γ) = _
    rw [ProbabilityTheory.cauchyMeasure_of_scale_ne_zero 0 hγ]
    rw [integral_withDensity_eq_integral_toReal_smul
      (ProbabilityTheory.measurable_cauchyPDF 0 γ)
      (Filter.Eventually.of_forall (fun t => by
        simp [ProbabilityTheory.cauchyPDF]))]
    apply integral_congr_ae
    filter_upwards [] with t
    simp [ProbabilityTheory.cauchyPDF, k,
      ENNReal.toReal_ofReal (hkpos t).le, smul_eq_mul]
  have hpoint (x : ℝ) :
      poissonAverage f y x ^ (2 * n) ≤
        (k ⋆[realMul, volume] F) x := by
    let u : ℝ → ℝ := fun t => f (x - t)
    have hu : Continuous u := hf.comp (continuous_const.sub continuous_id)
    obtain ⟨C, hC⟩ := compact_support_bound hf hfc
    have hui : Integrable u μ :=
      Integrable.of_bound hu.aestronglyMeasurable C
        (Filter.Eventually.of_forall (fun t => hC (x - t)))
    obtain ⟨D, hD⟩ := compact_support_bound hF hFc
    have hupi : Integrable (fun t => u t ^ (2 * n)) μ :=
      Integrable.of_bound (hu.pow (2 * n)).aestronglyMeasurable D
        (Filter.Eventually.of_forall (fun t => hD (x - t)))
    have hj :=
      (he.strictConvexOn_pow hm).convexOn.map_integral_le
        (continuous_id.pow (2 * n)).continuousOn isClosed_univ
        (Filter.Eventually.of_forall (fun _ => mem_univ _))
        hui hupi
    rw [hdensity u, hdensity (fun t => u t ^ (2 * n))] at hj
    rw [poissonAverage_eq_cauchy_convolution f hy x]
    change (∫ t : ℝ, k t * f (x - t)) ^ (2 * n) ≤
      ∫ t : ℝ, k t * F (x - t)
    simpa only [u, F] using hj
  have hnonneg (x : ℝ) : 0 ≤ poissonAverage f y x ^ (2 * n) :=
    he.pow_nonneg _
  have hleft : Integrable (fun x : ℝ => poissonAverage f y x ^ (2 * n)) := by
    apply hconv.mono' (hcontinuous.pow (2 * n)).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by
      change ‖poissonAverage f y x ^ (2 * n)‖ ≤
        (k ⋆[realMul, volume] F) x
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg x)]
      exact hpoint x)
  refine ⟨hleft, ?_⟩
  calc
    (∫ x : ℝ, poissonAverage f y x ^ (2 * n)) ≤
        ∫ x : ℝ, (k ⋆[realMul, volume] F) x :=
      integral_mono hleft hconv hpoint
    _ = realMul (∫ t : ℝ, k t) (∫ x : ℝ, F x) :=
      integral_convolution (L := realMul) hk hFi
    _ = ∫ x : ℝ, f x ^ (2 * n) := by
      simp [hkmass, realMul, F]

end RadialPower.ProjectedLinear
