import LinearCauchyTransformDecay
import LinearCauchyPoissonIdentity
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology

namespace RadialPower.ProjectedLinear

/-- Zero mass gives uniform quadratic decay of the actual shifted Cauchy
transform throughout the closed upper half-plane. -/
theorem shiftedCauchyTransform_zero_mean_weighted_bound {f : ℝ → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hzero : (∫ t : ℝ, f t) = 0)
    {y : ℝ} (hy : 0 < y) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 ≤ z.im →
      (1 + ‖z‖) ^ 2 * ‖shiftedCauchyTransform f y z‖ ≤ C := by
  obtain ⟨A, hA, hAs⟩ := hfc.isBounded.subset_ball_lt 0 (0 : ℝ)
  let K : ℝ := 1 + (1 + A + y) / y
  let K0 : ℝ := 1 + (1 + y) / y
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hK0 : 0 < K0 := by
    dsimp [K0]
    positivity
  have htf_cont : Continuous (fun t : ℝ => t * f t) :=
    continuous_id.mul hf
  have htf_comp : HasCompactSupport (fun t : ℝ => t * f t) :=
    hfc.mul_left
  have htf_int :
      Integrable (fun t : ℝ => t * f t) (volume : Measure ℝ) :=
    htf_cont.integrable_of_hasCompactSupport htf_comp
  have hmajor :
      Integrable (fun t : ℝ => ‖t * f t‖) (volume : Measure ℝ) :=
    htf_int.norm
  let L : ℝ := ∫ t : ℝ, ‖t * f t‖
  have hL : 0 ≤ L := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨K * K0 * L + 1, by positivity, ?_⟩
  intro z hz
  let w : ℂ := z + (y : ℂ) * Complex.I
  let D : ℝ → ℂ := fun t => (t : ℂ) - z - (y : ℂ) * Complex.I
  have hden (t : ℝ) : y ≤ ‖D t‖ := by
    have hh := Complex.abs_im_le_norm (D t)
    have he : (D t).im = -(z.im + y) := by
      simp [D, Complex.mul_im]
      ring
    rw [he, abs_neg, abs_of_nonneg (by linarith)] at hh
    linarith
  have hdenpos (t : ℝ) : 0 < ‖D t‖ := hy.trans_le (hden t)
  have hDnonzero (t : ℝ) : D t ≠ 0 :=
    norm_pos_iff.mp (hdenpos t)
  have hwden : y ≤ ‖w‖ := by
    have hh := Complex.abs_im_le_norm w
    have he : w.im = z.im + y := by
      simp [w, Complex.mul_im]
    rw [he, abs_of_nonneg (by linarith)] at hh
    linarith
  have hwpos : 0 < ‖w‖ := hy.trans_le hwden
  have hwnonzero : w ≠ 0 := norm_pos_iff.mp hwpos
  have hDw (t : ℝ) : D t = (t : ℂ) - w := by
    dsimp [D, w]
    ring

  have hfc_complex : HasCompactSupport (fun t : ℝ => (f t : ℂ)) :=
    hfc.comp_left (g := Complex.ofReal) rfl
  have hDcont : Continuous D := by
    dsimp [D]
    fun_prop
  have hi :
      Integrable (fun t : ℝ => (f t : ℂ) * (D t)⁻¹)
        (volume : Measure ℝ) :=
    ((Complex.continuous_ofReal.comp hf).mul
      (hDcont.inv₀ hDnonzero)).integrable_of_hasCompactSupport
        (hfc_complex.mul_right)
  have hfi : Integrable f (volume : Measure ℝ) :=
    hf.integrable_of_hasCompactSupport hfc
  have hc :
      Integrable (fun t : ℝ => (f t : ℂ) * w⁻¹)
        (volume : Measure ℝ) :=
    hfi.ofReal.mul_const w⁻¹
  have hcorr :
      (∫ t : ℝ, (f t : ℂ) * w⁻¹) = 0 := by
    rw [integral_mul_const, integral_complex_ofReal, hzero]
    simp
  have hkernel (t : ℝ) :
      (f t : ℂ) * (D t)⁻¹ + (f t : ℂ) * w⁻¹ =
        (t * f t : ℂ) * (w⁻¹ * (D t)⁻¹) := by
    have hrat : (D t)⁻¹ + w⁻¹ =
        (t : ℂ) * (w⁻¹ * (D t)⁻¹) := by
      rw [hDw t]
      have hsub : (t : ℂ) - w ≠ 0 := by
        rw [← hDw t]
        exact hDnonzero t
      field_simp [hwnonzero, hsub]
      ring
    calc
      (f t : ℂ) * (D t)⁻¹ + (f t : ℂ) * w⁻¹ =
          (f t : ℂ) * ((D t)⁻¹ + w⁻¹) := by ring
      _ = (f t : ℂ) * ((t : ℂ) * (w⁻¹ * (D t)⁻¹)) := by
        rw [hrat]
      _ = (t : ℂ) * (f t : ℂ) * (w⁻¹ * (D t)⁻¹) := by ring
  have htransform :
      shiftedCauchyTransform f y z =
        ∫ t : ℝ, (t * f t : ℂ) * (w⁻¹ * (D t)⁻¹) := by
    change (∫ t : ℝ, (f t : ℂ) * (D t)⁻¹) = _
    calc
      (∫ t : ℝ, (f t : ℂ) * (D t)⁻¹) =
          (∫ t : ℝ, (f t : ℂ) * (D t)⁻¹) +
            (∫ t : ℝ, (f t : ℂ) * w⁻¹) := by
        rw [hcorr, add_zero]
      _ = ∫ t : ℝ,
          (f t : ℂ) * (D t)⁻¹ + (f t : ℂ) * w⁻¹ :=
        (integral_add hi hc).symm
      _ = ∫ t : ℝ, (t * f t : ℂ) * (w⁻¹ * (D t)⁻¹) := by
        exact integral_congr_ae (Eventually.of_forall hkernel)

  have hz_w : ‖z‖ ≤ ‖w‖ + y := by
    have he : z = w - (y : ℂ) * Complex.I := by
      dsimp [w]
      ring
    calc
      ‖z‖ = ‖w - (y : ℂ) * Complex.I‖ := congrArg norm he
      _ ≤ ‖w‖ + ‖(y : ℂ) * Complex.I‖ := norm_sub_le _ _
      _ = ‖w‖ + y := by
        simp [Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hy]
  have hk0w : 1 + ‖z‖ ≤ K0 * ‖w‖ := by
    have he : ((1 + y) / y) * y = 1 + y :=
      div_mul_cancel₀ _ hy.ne'
    have hh := mul_le_mul_of_nonneg_left hwden
      (show 0 ≤ (1 + y) / y by positivity)
    dsimp [K0]
    nlinarith
  have hwinv : ‖w‖⁻¹ ≤ K0 / (1 + ‖z‖) := by
    apply (le_div_iff₀ (by positivity : 0 < 1 + ‖z‖)).2
    have hh := mul_le_mul_of_nonneg_right hk0w
      (inv_nonneg.mpr (norm_nonneg w))
    have he : (K0 * ‖w‖) * ‖w‖⁻¹ = K0 := by
      field_simp [hwpos.ne']
    rw [he] at hh
    nlinarith

  have hpoint (t : ℝ) :
      ‖(t * f t : ℂ) * (w⁻¹ * (D t)⁻¹)‖ ≤
        (K * K0 / (1 + ‖z‖) ^ 2) * ‖t * f t‖ := by
    by_cases hft : f t = 0
    · simp [hft]
    have ht : |t| ≤ A := by
      have hh : |t| < A := by
        simpa only [mem_ball, Real.dist_eq, sub_zero] using
          hAs (subset_tsupport f hft)
      exact hh.le
    have hzexpr : z = (t : ℂ) - (y : ℂ) * Complex.I - D t := by
      dsimp [D]
      ring
    have hnorm : ‖z‖ ≤ A + y + ‖D t‖ := by
      calc
        ‖z‖ = ‖(t : ℂ) - (y : ℂ) * Complex.I - D t‖ :=
          congrArg norm hzexpr
        _ ≤ ‖(t : ℂ) - (y : ℂ) * Complex.I‖ + ‖D t‖ :=
          norm_sub_le _ _
        _ ≤ (‖(t : ℂ)‖ + ‖(y : ℂ) * Complex.I‖) + ‖D t‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ A + y + ‖D t‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_I, mul_one, abs_of_pos hy]
          linarith
    have hkD : 1 + ‖z‖ ≤ K * ‖D t‖ := by
      have he : ((1 + A + y) / y) * y = 1 + A + y :=
        div_mul_cancel₀ _ hy.ne'
      have hh := mul_le_mul_of_nonneg_left (hden t)
        (show 0 ≤ (1 + A + y) / y by positivity)
      dsimp [K]
      nlinarith
    have hprod : (1 + ‖z‖) * ‖D t‖⁻¹ ≤ K := by
      calc
        _ ≤ (K * ‖D t‖) * ‖D t‖⁻¹ :=
          mul_le_mul_of_nonneg_right hkD
            (inv_nonneg.mpr (norm_nonneg _))
        _ = K := by field_simp [(hdenpos t).ne']
    have hdinv : ‖D t‖⁻¹ ≤ K / (1 + ‖z‖) := by
      apply (le_div_iff₀ (by positivity : 0 < 1 + ‖z‖)).2
      nlinarith
    have hboth :
        ‖w‖⁻¹ * ‖D t‖⁻¹ ≤
          (K0 / (1 + ‖z‖)) * (K / (1 + ‖z‖)) :=
      mul_le_mul hwinv hdinv
        (inv_nonneg.mpr (norm_nonneg _))
        (by positivity)
    have he :
        (K0 / (1 + ‖z‖)) * (K / (1 + ‖z‖)) =
          K * K0 / (1 + ‖z‖) ^ 2 := by
      field_simp [show 1 + ‖z‖ ≠ 0 from ne_of_gt (by positivity)]
    rw [he] at hboth
    simpa only [norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, mul_comm] using
      mul_le_mul_of_nonneg_right hboth (norm_nonneg (t * f t))

  have hbound :
      ‖shiftedCauchyTransform f y z‖ ≤
        (K * K0 / (1 + ‖z‖) ^ 2) * L := by
    rw [htransform]
    apply (norm_integral_le_of_norm_le
      (hmajor.const_mul (K * K0 / (1 + ‖z‖) ^ 2))
      (Eventually.of_forall hpoint)).trans_eq
    rw [integral_const_mul]
  have hh := mul_le_mul_of_nonneg_left hbound
    (show 0 ≤ (1 + ‖z‖) ^ 2 by positivity)
  have he :
      (1 + ‖z‖) ^ 2 *
        ((K * K0 / (1 + ‖z‖) ^ 2) * L) = K * K0 * L := by
    have hs : 1 + ‖z‖ ≠ 0 := ne_of_gt (by positivity)
    field_simp
  rw [he] at hh
  linarith

end RadialPower.ProjectedLinear
