import LinearCauchyTransformAnalytic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace RadialPower.ProjectedLinear

/-- The actual shifted Cauchy integral has uniform inverse-distance decay on
the entire closed upper half-plane, derived from the original compact datum. -/
theorem shiftedCauchyTransform_weighted_bound {f : ℝ → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) {y : ℝ} (hy : 0 < y) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 ≤ z.im →
      (1+‖z‖)*‖shiftedCauchyTransform f y z‖ ≤ C := by
  obtain ⟨A,hA,hAs⟩ := hfc.isBounded.subset_ball_lt 0 (0 : ℝ)
  let K := 1+(1+A+y)/y
  have hK : 0 < K := by dsimp [K]; positivity
  let L := ∫ t : ℝ, ‖f t‖
  have hL : 0 ≤ L := integral_nonneg (fun _ => norm_nonneg _)
  have hfi : Integrable (fun t : ℝ => ‖f t‖) :=
    (hf.integrable_of_hasCompactSupport hfc).norm
  refine ⟨K*L+1,by positivity,?_⟩
  intro z hz
  let D := fun t : ℝ => (t : ℂ)-z-(y : ℂ)*Complex.I
  have hden (t : ℝ) : y ≤ ‖D t‖ := by
    have hh := Complex.abs_im_le_norm (D t)
    have he : (D t).im = -(z.im+y) := by simp [D,Complex.mul_im]; ring
    rw [he,abs_neg,abs_of_nonneg (by linarith)] at hh
    linarith
  have hdenpos (t : ℝ) : 0 < ‖D t‖ := hy.trans_le (hden t)
  have hpoint (t : ℝ) : ‖(f t : ℂ)*(D t)⁻¹‖ ≤ (K/(1+‖z‖))*‖f t‖ := by
    by_cases hft : f t = 0
    · simp [hft]
    have ht : |t| ≤ A := by
      have hh : |t| < A := by
        simpa only [mem_ball,Real.dist_eq,sub_zero] using hAs (subset_tsupport f hft)
      exact hh.le
    have hzexpr : z = (t : ℂ)-(y : ℂ)*Complex.I-D t := by dsimp [D]; ring
    have hnorm : ‖z‖ ≤ A+y+‖D t‖ := by
      calc
        ‖z‖ = ‖(t : ℂ)-(y : ℂ)*Complex.I-D t‖ := congrArg norm hzexpr
        _ ≤ ‖(t : ℂ)-(y : ℂ)*Complex.I‖+‖D t‖ := norm_sub_le _ _
        _ ≤ (‖(t : ℂ)‖+‖(y : ℂ)*Complex.I‖)+‖D t‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ A+y+‖D t‖ := by simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,abs_of_pos hy]; linarith
    have hkD : 1+‖z‖ ≤ K*‖D t‖ := by
      have he : ((1+A+y)/y)*y = 1+A+y := div_mul_cancel₀ _ hy.ne'
      have hh := mul_le_mul_of_nonneg_left (hden t) (show 0 ≤ (1+A+y)/y by positivity)
      dsimp [K]
      nlinarith
    have hprod : (1+‖z‖)*‖D t‖⁻¹ ≤ K := by
      calc
        _ ≤ (K*‖D t‖)*‖D t‖⁻¹ := mul_le_mul_of_nonneg_right hkD (inv_nonneg.mpr (norm_nonneg _))
        _ = K := by field_simp [(hdenpos t).ne']
    have hinv : ‖D t‖⁻¹ ≤ K/(1+‖z‖) := by
      apply (le_div_iff₀ (by positivity : 0 < 1+‖z‖)).2
      nlinarith
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_inv,mul_comm] using
      mul_le_mul_of_nonneg_right hinv (norm_nonneg (f t))
  have hbound : ‖shiftedCauchyTransform f y z‖ ≤ (K/(1+‖z‖))*L := by
    apply (norm_integral_le_of_norm_le (hfi.const_mul (K/(1+‖z‖)))
      (Eventually.of_forall hpoint)).trans_eq
    rw [integral_const_mul]
  have hh := mul_le_mul_of_nonneg_left hbound (show 0 ≤ 1+‖z‖ by positivity)
  have he : (1+‖z‖)*((K/(1+‖z‖))*L) = K*L := by field_simp
  rw [he] at hh
  linarith

end RadialPower.ProjectedLinear
