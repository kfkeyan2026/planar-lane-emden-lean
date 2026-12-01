import LinearRegularizedHilbertEven
import LinearHilbertCauchyIdentity
import LinearSymmetricHilbertLimit
import Mathlib

set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace RadialPower.ProjectedLinear

private theorem data_majorant_regularized_pointwise_bound
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {K : ℝ} (hK : ∀ t : ℝ, ‖deriv f t‖ ≤ K)
    (y x t : ℝ) (ht : 0 < t) :
    ‖(f (x + t) - f (x - t)) * t / (t ^ 2 + y ^ 2)‖ ≤
      2 * K := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hmv :
      ‖f (x + t) - f (x - t)‖ ≤
        K * ‖(x + t) - (x - t)‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hf.differentiable (by norm_num)).differentiableAt)
      (fun z _ => hK z)
      convex_univ (mem_univ (x - t)) (mem_univ (x + t))
  have hdist : ‖(x + t) - (x - t)‖ = 2 * t := by
    rw [show (x + t) - (x - t) = 2 * t by ring,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hdist] at hmv
  have hd : 0 < t ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg y]
  simp only [norm_div, norm_mul, Real.norm_eq_abs]
  rw [abs_of_pos ht, abs_of_pos hd]
  apply (div_le_iff₀ hd).2
  have hm := mul_le_mul_of_nonneg_right hmv ht.le
  simp only [Real.norm_eq_abs] at hm
  nlinarith [mul_nonneg hK0 (sq_nonneg y)]

private theorem data_majorant_regularized_symmetric_bound
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f)
    {A K : ℝ} (hA0 : 0 < A)
    (hA : tsupport f ⊆ Metric.ball 0 A)
    (hK : ∀ t : ℝ, ‖deriv f t‖ ≤ K)
    (y x : ℝ) (hy : 0 < y) :
    ‖regularizedSymmetricHilbert f y x‖ ≤
      (2 * K) * (A + |x| + 1) := by
  let R : ℝ := A + |x| + 1
  let q : ℝ → ℝ :=
    fun t => (f (x + t) - f (x - t)) * t / (t ^ 2 + y ^ 2)
  let g : ℝ → ℝ :=
    (Icc (0 : ℝ) R).indicator (fun _ => 2 * K)
  have hR : 0 ≤ R := by
    dsimp [R]
    positivity
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have htail : ∀ t : ℝ, R < t → q t = 0 := by
    intro t ht
    have hp : A < x + t := by
      dsimp [R] at ht
      linarith [neg_abs_le x]
    have hm : x - t < -A := by
      dsimp [R] at ht
      linarith [le_abs_self x]
    have hp' : x + t ∉ tsupport f := by
      intro hs
      have hb : |x + t| < A := by
        simpa [Metric.mem_ball, Real.dist_eq] using hA hs
      linarith [le_abs_self (x + t)]
    have hm' : x - t ∉ tsupport f := by
      intro hs
      have hb : |x - t| < A := by
        simpa [Metric.mem_ball, Real.dist_eq] using hA hs
      linarith [neg_abs_le (x - t)]
    dsimp [q]
    rw [image_eq_zero_of_notMem_tsupport hp',
      image_eq_zero_of_notMem_tsupport hm']
    simp
  have hg : Integrable g (volume : Measure ℝ) := by
    exact (integrable_indicator_iff measurableSet_Icc).2
      continuous_const.integrableOn_Icc
  have hq :
      Integrable ((Ioi (0 : ℝ)).indicator q) (volume : Measure ℝ) :=
    (integrable_indicator_iff measurableSet_Ioi).2
      (regularizedSymmetricHilbert_integrableOn hf hfc x y hy)
  have hbound :
      ∀ t : ℝ, ‖(Ioi (0 : ℝ)).indicator q t‖ ≤ g t := by
    intro t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
      by_cases htR : t ≤ R
      · change ‖q t‖ ≤
          (Icc (0 : ℝ) R).indicator (fun _ => 2 * K) t
        rw [indicator_of_mem (show t ∈ Icc (0 : ℝ) R from ⟨ht.le, htR⟩)]
        exact data_majorant_regularized_pointwise_bound hf hK y x t ht
      · have hn : t ∉ Icc (0 : ℝ) R :=
          fun hs => htR hs.2
        change ‖q t‖ ≤
          (Icc (0 : ℝ) R).indicator (fun _ => 2 * K) t
        rw [indicator_of_notMem hn, htail t (lt_of_not_ge htR)]
        simp
    · rw [indicator_of_notMem
        (show t ∉ Ioi (0 : ℝ) from ht), norm_zero]
      dsimp [g]
      exact indicator_nonneg (fun _ _ => by positivity) t
  have hgint : (∫ t : ℝ, g t) = (2 * K) * R := by
    dsimp [g]
    rw [integral_indicator measurableSet_Icc]
    simp [integral_const, hR, mul_comm]
  calc
    ‖regularizedSymmetricHilbert f y x‖ =
        ‖∫ t : ℝ, (Ioi (0 : ℝ)).indicator q t‖ := by
      rw [integral_indicator measurableSet_Ioi]
      rfl
    _ ≤ ∫ t : ℝ, ‖(Ioi (0 : ℝ)).indicator q t‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, g t :=
      integral_mono_ae hq.norm hg (Eventually.of_forall hbound)
    _ = (2 * K) * (A + |x| + 1) := hgint

private theorem data_majorant_zero_mean_cauchy_far_bound
    {f : ℝ → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f)
    (hzero : (∫ t : ℝ, f t) = 0)
    {A : ℝ} (hA0 : 0 < A)
    (hA : tsupport f ⊆ Metric.ball 0 A)
    {y x : ℝ} (hy : 0 < y) (hx : 2 * A + 2 < |x|) :
    ‖shiftedCauchyTransform f y (x : ℂ)‖ ≤
      (2 * (∫ t : ℝ, |t * f t|)) / x ^ 2 := by
  let w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  let D : ℝ → ℂ :=
    fun t => (t : ℂ) - (x : ℂ) - (y : ℂ) * Complex.I
  have hDnz (t : ℝ) : D t ≠ 0 := by
    intro he
    have him := congrArg Complex.im he
    simp [D, Complex.mul_im] at him
    linarith
  have hwnz : w ≠ 0 := by
    intro he
    have him := congrArg Complex.im he
    simp [w, Complex.mul_im] at him
    linarith
  have hDw (t : ℝ) : D t = (t : ℂ) - w := by
    dsimp [D, w]
    ring
  have hi :
      Integrable (fun t : ℝ => (f t : ℂ) * (D t)⁻¹)
        (volume : Measure ℝ) :=
    shiftedCauchyTransform_integrable hf hfc hy x
  have hfi : Integrable f (volume : Measure ℝ) :=
    hf.integrable_of_hasCompactSupport hfc
  have hc :
      Integrable (fun t : ℝ => (f t : ℂ) * w⁻¹)
        (volume : Measure ℝ) :=
    hfi.ofReal.mul_const w⁻¹
  have hcorr : (∫ t : ℝ, (f t : ℂ) * w⁻¹) = 0 := by
    rw [integral_mul_const, integral_complex_ofReal, hzero]
    simp
  have hkernel (t : ℝ) :
      (f t : ℂ) * (D t)⁻¹ + (f t : ℂ) * w⁻¹ =
        (t * f t : ℂ) * (w⁻¹ * (D t)⁻¹) := by
    have hrat :
        (D t)⁻¹ + w⁻¹ =
          (t : ℂ) * (w⁻¹ * (D t)⁻¹) := by
      rw [hDw t]
      have hsub : (t : ℂ) - w ≠ 0 := by
        rw [← hDw t]
        exact hDnz t
      field_simp [hwnz, hsub]
      ring
    calc
      (f t : ℂ) * (D t)⁻¹ + (f t : ℂ) * w⁻¹ =
          (f t : ℂ) * ((D t)⁻¹ + w⁻¹) := by ring
      _ = (f t : ℂ) * ((t : ℂ) * (w⁻¹ * (D t)⁻¹)) := by
        rw [hrat]
      _ = (t : ℂ) * (f t : ℂ) * (w⁻¹ * (D t)⁻¹) := by ring
  let k : ℝ → ℂ :=
    fun t => (t * f t : ℂ) * (w⁻¹ * (D t)⁻¹)
  have hk : Integrable k (volume : Measure ℝ) :=
    (hi.add hc).congr (Eventually.of_forall hkernel)
  have htransform :
      shiftedCauchyTransform f y (x : ℂ) = ∫ t : ℝ, k t := by
    change (∫ t : ℝ, (f t : ℂ) * (D t)⁻¹) = _
    calc
      (∫ t : ℝ, (f t : ℂ) * (D t)⁻¹) =
          (∫ t : ℝ, (f t : ℂ) * (D t)⁻¹) +
            (∫ t : ℝ, (f t : ℂ) * w⁻¹) := by
        rw [hcorr, add_zero]
      _ = ∫ t : ℝ,
          (f t : ℂ) * (D t)⁻¹ + (f t : ℂ) * w⁻¹ :=
        (integral_add hi hc).symm
      _ = ∫ t : ℝ, k t :=
        integral_congr_ae (Eventually.of_forall hkernel)
  have hx0 : 0 < |x| := by linarith
  have hx2 : 0 < x ^ 2 := by
    nlinarith [sq_abs x]
  have hw : |x| ≤ ‖w‖ := by
    simpa [w, Complex.mul_re] using Complex.abs_re_le_norm w
  have hmoment :
      Integrable (fun t : ℝ => |t * f t|) (volume : Measure ℝ) := by
    have hiTF :
        Integrable (fun t : ℝ => t * f t) (volume : Measure ℝ) :=
      (continuous_id.mul hf).integrable_of_hasCompactSupport hfc.mul_left
    simpa only [Real.norm_eq_abs] using hiTF.norm
  have hpoint :
      ∀ t : ℝ, ‖k t‖ ≤ |t * f t| * (2 / x ^ 2) := by
    intro t
    by_cases hs : t ∈ tsupport f
    · have htA : |t| < A := by
        simpa [Metric.mem_ball, Real.dist_eq] using hA hs
      have hDx : |t - x| ≤ ‖D t‖ := by
        simpa [D, Complex.mul_re] using Complex.abs_re_le_norm (D t)
      have htri : |x| ≤ |t| + |t - x| := by
        have hh := abs_add_le t (x - t)
        rw [show t + (x - t) = x by ring] at hh
        simpa [abs_sub_comm] using hh
      have hD : |x| / 2 ≤ ‖D t‖ := by linarith
      have hw0 : 0 < ‖w‖ := hx0.trans_le hw
      have hD0 : 0 < ‖D t‖ := by linarith
      have hp : x ^ 2 ≤ 2 * (‖w‖ * ‖D t‖) := by
        have hm := mul_le_mul hw hD (by positivity) (norm_nonneg w)
        nlinarith [sq_abs x]
      have hinv : ‖w‖⁻¹ * ‖D t‖⁻¹ ≤ 2 / x ^ 2 := by
        rw [← mul_inv, inv_eq_one_div]
        apply (div_le_div_iff₀ (mul_pos hw0 hD0) hx2).2
        simpa using hp
      dsimp [k]
      simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      simpa only [abs_mul] using
        mul_le_mul_of_nonneg_left hinv (abs_nonneg (t * f t))
    · have hfzero := image_eq_zero_of_notMem_tsupport hs
      simp [k, hfzero]
  calc
    ‖shiftedCauchyTransform f y (x : ℂ)‖ =
        ‖∫ t : ℝ, k t‖ := congrArg norm htransform
    _ ≤ ∫ t : ℝ, ‖k t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, |t * f t| * (2 / x ^ 2) :=
      integral_mono_ae hk.norm (hmoment.mul_const _)
        (Eventually.of_forall hpoint)
    _ = (2 * (∫ t : ℝ, |t * f t|)) / x ^ 2 := by
      rw [integral_mul_const]
      ring

theorem regularizedHilbert_uniform_data_majorant
    {A K L : ℝ} (hA0 : 0 < A) (hK0 : 0 ≤ K) (hL0 : 0 ≤ L) :
    ∃ B : ℝ, 0 < B ∧ ∀ (f : ℝ → ℝ), ContDiff ℝ 1 f → HasCompactSupport f →
      (∫ t : ℝ, f t) = 0 →
      tsupport f ⊆ Metric.ball 0 A →
      (∀ t : ℝ, ‖deriv f t‖ ≤ K) →
      (∫ t : ℝ, |t * f t|) ≤ L →
      ∀ y : ℝ, 0 < y → ∀ x : ℝ,
        ‖regularizedHilbert f y x‖ ≤ B / (1 + x ^ 2) := by
  let C : ℝ := 2 * K * (3 * A + 4)
  let R : ℝ := 2 * A + 2
  let B : ℝ := Real.pi⁻¹ * (C * (1 + R ^ 2) + 4 * L) + 1
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hR : 0 < R := by
    dsimp [R]
    positivity
  have hpi : 0 < Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
  have hB : 0 < B := by
    dsimp [B]
    positivity
  refine ⟨B, hB, ?_⟩
  intro f hf hfc hzero hA hK hmomentL y hy x
  have hd : 0 < 1 + x ^ 2 := by positivity
  have hscale :
      ‖regularizedHilbert f y x‖ =
        Real.pi⁻¹ * ‖(shiftedCauchyTransform f y (x : ℂ)).re‖ := by
    unfold regularizedHilbert
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos hpi]
  by_cases hx : |x| ≤ R
  · have hs :=
      data_majorant_regularized_symmetric_bound hf hfc hA0 hA hK y x hy
    have hsC : ‖regularizedSymmetricHilbert f y x‖ ≤ C := by
      dsimp [C]
      dsimp [R] at hx
      have hm :
          (2 * K) * (A + |x| + 1) ≤
            (2 * K) * (3 * A + 4) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact hs.trans hm
    have hxx : x ^ 2 ≤ R ^ 2 := by
      nlinarith [sq_abs x, abs_nonneg x]
    have hnear : ‖regularizedHilbert f y x‖ ≤ Real.pi⁻¹ * C := by
      rw [hscale,
        shiftedCauchyTransform_re_eq_regularizedSymmetricHilbert
          hf.continuous hfc hy x]
      exact mul_le_mul_of_nonneg_left hsC hpi.le
    apply (le_div_iff₀ hd).2
    have hm := mul_le_mul_of_nonneg_right hnear hd.le
    have hm' :
        (Real.pi⁻¹ * C) * (1 + x ^ 2) ≤
          (Real.pi⁻¹ * C) * (1 + R ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hlast :
        (Real.pi⁻¹ * C) * (1 + R ^ 2) ≤ B := by
      dsimp [B]
      nlinarith [mul_nonneg hpi.le hL0]
    exact hm.trans (hm'.trans hlast)
  · have hxfar : 2 * A + 2 < |x| := by
      dsimp [R] at hx
      exact lt_of_not_ge hx
    have hx2 : 0 < x ^ 2 := by
      nlinarith [sq_abs x]
    have hxone : 1 ≤ x ^ 2 := by
      nlinarith [sq_abs x]
    have hfar :
        ‖shiftedCauchyTransform f y (x : ℂ)‖ ≤ (2 * L) / x ^ 2 := by
      have hm :=
        data_majorant_zero_mean_cauchy_far_bound
          hf.continuous hfc hzero hA0 hA hy hxfar
      exact hm.trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmomentL (by norm_num)) hx2.le)
    have hre :
        ‖(shiftedCauchyTransform f y (x : ℂ)).re‖ ≤
          ‖shiftedCauchyTransform f y (x : ℂ)‖ := by
      simpa only [Real.norm_eq_abs] using
        Complex.abs_re_le_norm (shiftedCauchyTransform f y (x : ℂ))
    have hdecay :
        (2 * L) / x ^ 2 ≤ (4 * L) / (1 + x ^ 2) := by
      apply (div_le_div_iff₀ hx2 hd).2
      nlinarith [mul_nonneg hL0 (sub_nonneg.mpr hxone)]
    have hsmall : Real.pi⁻¹ * (4 * L) ≤ B := by
      dsimp [B]
      have hn : 0 ≤ Real.pi⁻¹ * (C * (1 + R ^ 2)) := by
        positivity
      nlinarith
    calc
      ‖regularizedHilbert f y x‖ =
          Real.pi⁻¹ * ‖(shiftedCauchyTransform f y (x : ℂ)).re‖ :=
        hscale
      _ ≤ Real.pi⁻¹ * ((2 * L) / x ^ 2) :=
        mul_le_mul_of_nonneg_left (hre.trans hfar) hpi.le
      _ ≤ Real.pi⁻¹ * ((4 * L) / (1 + x ^ 2)) :=
        mul_le_mul_of_nonneg_left hdecay hpi.le
      _ = (Real.pi⁻¹ * (4 * L)) / (1 + x ^ 2) := by ring
      _ ≤ B / (1 + x ^ 2) :=
        div_le_div_of_nonneg_right hsmall hd.le

end RadialPower.ProjectedLinear
