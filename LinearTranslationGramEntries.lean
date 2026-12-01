import LinearCanonicalTranslationGram
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set MeasureTheory PlanarRadial RadialShooting
noncomputable section

namespace RadialPower.LinearInverse

/-- Literal matrix entry: coordinate i of the testing weight and actual
coordinate j spatial derivative of the two profiles. -/
def translationGramEntryIntegrand {s : ℝ} (sol : Solution s) (cu cv : ℝ)
    (i j : Fin 2) (x : GramPlane) : ℝ :=
  Real.exp (equalProfile ‖x‖) * (x i / (8 + ‖x‖^2)) *
    (cu * fderiv ℝ (fun y : GramPlane => sol.u ‖y‖) x (EuclideanSpace.basisFun (Fin 2) ℝ j) +
      cv * fderiv ℝ (fun y : GramPlane => sol.v ‖y‖) x (EuclideanSpace.basisFun (Fin 2) ℝ j))

theorem translationGramEntryIntegrand_eq {s : ℝ} (sol : Solution s) (cu cv : ℝ)
    (i j : Fin 2) (x : GramPlane) :
    translationGramEntryIntegrand sol cu cv i j x =
      Real.exp (equalProfile ‖x‖) * (x i * x j / (8 + ‖x‖^2)) *
        (cu * massAverage (fun t => -Real.exp (sol.v t)) ‖x‖ +
          cv * massAverage (fun t => -Real.exp (sol.u t)) ‖x‖) := by
  rw [translationGramEntryIntegrand,
    (sol.equation_u.radial_hasFDerivAt_massAverage sol.initial_du x).fderiv,
    (sol.equation_v.radial_hasFDerivAt_massAverage sol.initial_dv x).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_basisFun_real]
  ring

theorem translationGramEntryIntegrand_diag {s : ℝ} (sol : Solution s) (cu cv : ℝ)
    (i : Fin 2) (x : GramPlane) :
    translationGramEntryIntegrand sol cu cv i i x =
      translationGramIntegrand sol cu cv (EuclideanSpace.basisFun (Fin 2) ℝ i) x := by
  simp only [translationGramEntryIntegrand, translationGramIntegrand,
    EuclideanSpace.inner_basisFun_real]

theorem translationGramEntryIntegrand_continuous {s : ℝ} (sol : Solution s)
    (cu cv : ℝ) (i j : Fin 2) : Continuous (translationGramEntryIntegrand sol cu cv i j) := by
  have hW : Continuous (fun x : GramPlane => Real.exp (equalProfile ‖x‖)) :=
    Real.continuous_exp.comp ((continuous_iff_continuousAt.mpr
      (fun r => (equalProfile_derivative r).continuousAt)).comp continuous_norm)
  have hu : Continuous (fun x : GramPlane => fderiv ℝ (fun y : GramPlane => sol.u ‖y‖) x
      (EuclideanSpace.basisFun (Fin 2) ℝ j)) :=
    (sol.toPlanarEntire.smooth_u.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hv : Continuous (fun x : GramPlane => fderiv ℝ (fun y : GramPlane => sol.v ‖y‖) x
      (EuclideanSpace.basisFun (Fin 2) ℝ j)) :=
    (sol.toPlanarEntire.smooth_v.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact (hW.mul ((PiLp.continuous_apply 2 _ i).div
    (continuous_const.add (continuous_norm.pow 2)) (fun x => by
      change (8 + ‖x‖^2 : ℝ) ≠ 0
      positivity))).mul ((continuous_const.mul hu).add (continuous_const.mul hv))

theorem translationGramEntryIntegrand_bound {s : ℝ} (sol : Solution s)
    {cu cv : ℝ} (hcu : 0 ≤ cu) (hcv : 0 ≤ cv) (i j : Fin 2) (x : GramPlane) :
    |translationGramEntryIntegrand sol cu cv i j x| ≤
      ((cu + cv * Real.exp s) / 2) * Real.exp (equalProfile ‖x‖) := by
  rw [translationGramEntryIntegrand_eq, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos (by positivity : 0 < 8+‖x‖^2)]
  have ha := actual_source_average_bound sol (norm_nonneg x)
  have hc : |cu * massAverage (fun t => -Real.exp (sol.v t)) ‖x‖ +
      cv * massAverage (fun t => -Real.exp (sol.u t)) ‖x‖| ≤
      (cu + cv * Real.exp s) / 2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hcu, abs_of_nonneg hcv]
    nlinarith [mul_le_mul_of_nonneg_left ha.1 hcu, mul_le_mul_of_nonneg_left ha.2 hcv]
  have hxi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hxj : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  have hfrac : |x i * x j| / (8 + ‖x‖^2) ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 8 + ‖x‖^2)).mpr
    rw [abs_mul]
    have hmul := mul_le_mul hxi hxj (abs_nonneg _) (norm_nonneg x)
    nlinarith
  calc
    _ ≤ (Real.exp (equalProfile ‖x‖) * 1) * ((cu + cv * Real.exp s) / 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hfrac (Real.exp_pos _).le) hc
        (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem translationGramEntryIntegrand_integrable {s : ℝ} (sol : Solution s)
    {cu cv : ℝ} (hcu : 0 ≤ cu) (hcv : 0 ≤ cv) (i j : Fin 2) :
    Integrable (translationGramEntryIntegrand sol cu cv i j) := by
  have hW : Integrable (fun x : GramPlane => Real.exp (equalProfile ‖x‖)) :=
    entire_plane_radial_integrable_iff _ |>.mpr equalSolution_finite_mass.1
  apply (hW.const_mul ((cu + cv * Real.exp s) / 2)).mono'
    (translationGramEntryIntegrand_continuous sol cu cv i j).aestronglyMeasurable
  exact ae_of_all _ (fun x => by
    simpa only [Real.norm_eq_abs] using translationGramEntryIntegrand_bound sol hcu hcv i j x)

end RadialPower.LinearInverse
