import LinearTranslationGramMatrix
import FinitePowerLocalSources

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
noncomputable section

namespace RadialPower.LinearInverse

def finiteTranslationGramEntry {p q s : ℝ} (a : PowerSolution p q s) (cu cv : ℝ)
    (i j : Fin 2) (x : GramPlane) : ℝ :=
  Real.exp (equalProfile ‖x‖) * (x i / (8 + ‖x‖^2)) *
    (cu * fderiv ℝ (fun y : GramPlane => a.u ‖y‖) x (EuclideanSpace.basisFun (Fin 2) ℝ j) +
      cv * fderiv ℝ (fun y : GramPlane => a.v ‖y‖) x (EuclideanSpace.basisFun (Fin 2) ℝ j))

theorem finiteTranslationGramEntry_eq {p q s : ℝ} (a : PowerSolution p q s) (cu cv : ℝ)
    (i j : Fin 2) (x : GramPlane) :
    finiteTranslationGramEntry a cu cv i j x =
      Real.exp (equalProfile ‖x‖) * (x i * x j / (8 + ‖x‖^2)) *
        (cu * massAverage (fun t => -powerSource p (a.v t)) ‖x‖ +
          cv * massAverage (fun t => -powerSource q (a.u t)) ‖x‖) := by
  rw [finiteTranslationGramEntry,
    (a.equation_u.radial_hasFDerivAt_massAverage a.initial_du x).fderiv,
    (a.equation_v.radial_hasFDerivAt_massAverage a.initial_dv x).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_basisFun_real]
  ring

theorem finite_source_average_bound {p q s r : ℝ} (a : PowerSolution p q s)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 ≤ r) :
    |massAverage (fun t => -powerSource p (a.v t)) r| ≤ 1/2 ∧
      |massAverage (fun t => -powerSource q (a.u t)) r| ≤ Real.exp s/2 := by
  constructor
  · apply massAverage_abs_le a.equation_u.continuous_source hr
    intro t ht
    rw [abs_neg, abs_of_nonneg (powerSource_nonneg _ _)]
    exact (powerSource_le_exp hp _).trans (Real.exp_le_one_iff.mpr (a.central_bounds t ht).2)
  · apply massAverage_abs_le a.equation_v.continuous_source hr
    intro t ht
    rw [abs_neg, abs_of_nonneg (powerSource_nonneg _ _)]
    exact (powerSource_le_exp hq _).trans (Real.exp_le_exp.mpr (a.central_bounds t ht).1)

theorem coordinate_gram_factor_le_one (x : GramPlane) (i j : Fin 2) :
    |x i*x j/(8+‖x‖^2)| ≤ 1 := by
  rw [abs_div, abs_of_pos (by positivity : 0 < 8+‖x‖^2)]
  apply (div_le_one (by positivity : 0 < 8+‖x‖^2)).mpr
  rw [abs_mul]
  have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hj : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  have hm := mul_le_mul hi hj (abs_nonneg _) (norm_nonneg x)
  nlinarith

theorem finiteTranslationGramEntry_continuous {p q s : ℝ} (a : PowerSolution p q s)
    (cu cv : ℝ) (i j : Fin 2) : Continuous (finiteTranslationGramEntry a cu cv i j) := by
  have hW : Continuous (fun x : GramPlane => Real.exp (equalProfile ‖x‖)) :=
    Real.continuous_exp.comp ((continuous_iff_continuousAt.mpr
      (fun r => (equalProfile_derivative r).continuousAt)).comp continuous_norm)
  have hu : ContDiff ℝ 1 (fun y : GramPlane => a.u ‖y‖) :=
    radial_contDiff_one a.equation_u.continuous_slope a.equation_u.derivative a.initial_du
  have hv : ContDiff ℝ 1 (fun y : GramPlane => a.v ‖y‖) :=
    radial_contDiff_one a.equation_v.continuous_slope a.equation_v.derivative a.initial_dv
  exact (hW.mul ((PiLp.continuous_apply 2 _ i).div
    (continuous_const.add (continuous_norm.pow 2)) (fun x => by
      change (8 + ‖x‖^2 : ℝ) ≠ 0
      positivity))).mul ((continuous_const.mul
        ((hu.continuous_fderiv (by norm_num)).clm_apply continuous_const)).add
      (continuous_const.mul ((hv.continuous_fderiv (by norm_num)).clm_apply continuous_const)))

theorem finiteTranslationGramEntry_bound {p q s : ℝ} (a : PowerSolution p q s)
    (hp : 0 < p) (hq : 0 < q) {cu cv : ℝ} (hcu : 0 ≤ cu) (hcv : 0 ≤ cv)
    (i j : Fin 2) (x : GramPlane) :
    |finiteTranslationGramEntry a cu cv i j x| ≤
      ((cu+cv*Real.exp s)/2) * Real.exp (equalProfile ‖x‖) := by
  rw [finiteTranslationGramEntry_eq, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have ha := finite_source_average_bound a hp hq (norm_nonneg x)
  have hc : |cu * massAverage (fun t => -powerSource p (a.v t)) ‖x‖ +
      cv * massAverage (fun t => -powerSource q (a.u t)) ‖x‖| ≤ (cu+cv*Real.exp s)/2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hcu, abs_of_nonneg hcv]
    nlinarith [mul_le_mul_of_nonneg_left ha.1 hcu, mul_le_mul_of_nonneg_left ha.2 hcv]
  calc
    _ ≤ (Real.exp (equalProfile ‖x‖) * 1) * ((cu+cv*Real.exp s)/2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (coordinate_gram_factor_le_one x i j)
        (Real.exp_pos _).le) hc (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem finiteTranslationGramEntry_integrable {p q s : ℝ} (a : PowerSolution p q s)
    (hp : 0 < p) (hq : 0 < q) {cu cv : ℝ} (hcu : 0 ≤ cu) (hcv : 0 ≤ cv)
    (i j : Fin 2) : Integrable (finiteTranslationGramEntry a cu cv i j) := by
  have hW : Integrable (fun x : GramPlane => Real.exp (equalProfile ‖x‖)) :=
    entire_plane_radial_integrable_iff _ |>.mpr equalSolution_finite_mass.1
  apply (hW.const_mul ((cu+cv*Real.exp s)/2)).mono'
    (finiteTranslationGramEntry_continuous a cu cv i j).aestronglyMeasurable
  exact ae_of_all _ (fun x => by
    simpa only [Real.norm_eq_abs] using finiteTranslationGramEntry_bound a hp hq hcu hcv i j x)

end RadialPower.LinearInverse
