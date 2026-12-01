import LinearTranslationGramPointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set MeasureTheory PlanarRadial RadialShooting
noncomputable section

namespace RadialPower.LinearInverse

theorem translationGramIntegrand_continuous {s : ℝ} (sol : Solution s)
    (cu cv : ℝ) (e : GramPlane) : Continuous (translationGramIntegrand sol cu cv e) := by
  have hW : Continuous (fun x : GramPlane => Real.exp (equalProfile ‖x‖)) :=
    Real.continuous_exp.comp ((continuous_iff_continuousAt.mpr
      (fun r => (equalProfile_derivative r).continuousAt)).comp continuous_norm)
  have hu : Continuous (fun x : GramPlane => fderiv ℝ (fun y : GramPlane => sol.u ‖y‖) x e) :=
    (sol.toPlanarEntire.smooth_u.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hv : Continuous (fun x : GramPlane => fderiv ℝ (fun y : GramPlane => sol.v ‖y‖) x e) :=
    (sol.toPlanarEntire.smooth_v.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact (hW.mul ((continuous_id.inner continuous_const).div
    (continuous_const.add (continuous_norm.pow 2)) (fun x => by
      change (8 + ‖x‖^2 : ℝ) ≠ 0
      positivity))).mul
      ((continuous_const.mul hu).add (continuous_const.mul hv))

theorem translationGramIntegrand_bound {s : ℝ} (sol : Solution s)
    {cu cv : ℝ} (hcu : 0 ≤ cu) (hcv : 0 ≤ cv) {e : GramPlane} (he : ‖e‖ = 1)
    (x : GramPlane) :
    |translationGramIntegrand sol cu cv e x| ≤
      ((cu + cv * Real.exp s) / 2) * Real.exp (equalProfile ‖x‖) := by
  rw [translationGramIntegrand_eq, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg (show
      0 ≤ (inner ℝ x e)^2 / (8 + ‖x‖^2) by positivity)]
  have ha := actual_source_average_bound sol (norm_nonneg x)
  have hc : |cu * massAverage (fun t => -Real.exp (sol.v t)) ‖x‖ +
      cv * massAverage (fun t => -Real.exp (sol.u t)) ‖x‖| ≤
      (cu + cv * Real.exp s) / 2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hcu, abs_of_nonneg hcv]
    nlinarith [mul_le_mul_of_nonneg_left ha.1 hcu, mul_le_mul_of_nonneg_left ha.2 hcv]
  have heval : |inner ℝ x e| ≤ ‖x‖ := by simpa [he] using abs_real_inner_le_norm x e
  have hsquare : (inner ℝ x e)^2 ≤ ‖x‖^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (inner ℝ x e)) (norm_nonneg x)).mpr heval
  have hfrac : (inner ℝ x e)^2 / (8 + ‖x‖^2) ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 8 + ‖x‖^2)).mpr
    linarith
  calc
    _ ≤ (Real.exp (equalProfile ‖x‖) * 1) * ((cu + cv * Real.exp s) / 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hfrac (Real.exp_pos _).le) hc
        (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem translationGramIntegrand_integrable {s : ℝ} (sol : Solution s)
    {cu cv : ℝ} (hcu : 0 ≤ cu) (hcv : 0 ≤ cv) {e : GramPlane} (he : ‖e‖ = 1) :
    Integrable (translationGramIntegrand sol cu cv e) := by
  have hW : Integrable (fun x : GramPlane => Real.exp (equalProfile ‖x‖)) :=
    entire_plane_radial_integrable_iff _ |>.mpr equalSolution_finite_mass.1
  apply (hW.const_mul ((cu + cv * Real.exp s) / 2)).mono'
    (translationGramIntegrand_continuous sol cu cv e).aestronglyMeasurable
  exact ae_of_all _ (fun x => by
    simpa only [Real.norm_eq_abs] using translationGramIntegrand_bound sol hcu hcv he x)

/-- Genuine strict negativity of the literal planar translation Gram integral. -/
theorem translationGram_integral_negative {s : ℝ} (sol : Solution s)
    {cu cv : ℝ} (hcu : 0 < cu) (hcv : 0 < cv) {e : GramPlane} (he : ‖e‖ = 1) :
    (∫ x : GramPlane, translationGramIntegrand sol cu cv e x) < 0 := by
  have hi := translationGramIntegrand_integrable sol hcu.le hcv.le he
  have hpos := integral_pos_of_integrable_nonneg_nonzero
    (translationGramIntegrand_continuous sol cu cv e).neg hi.neg
    (fun x => neg_nonneg.mpr (translationGramIntegrand_nonpos sol hcu.le hcv.le e x))
    (show -translationGramIntegrand sol cu cv e e ≠ 0 from
      ne_of_gt (neg_pos.mpr (translationGramIntegrand_negative_at_unit sol hcu hcv he)))
  change 0 < ∫ x : GramPlane, -translationGramIntegrand sol cu cv e x at hpos
  rw [integral_neg] at hpos
  exact neg_pos.mp hpos

end RadialPower.LinearInverse
