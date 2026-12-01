import RadialShootingPlanar
import RadialEntirePlaneMass
import RadialMassAverageBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set MeasureTheory PlanarRadial RadialShooting
open scoped RealInnerProductSpace
noncomputable section

namespace RadialPower.LinearInverse

abbrev GramPlane := RadialShooting.MassPlane

theorem massAverage_abs_le {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {M r : ℝ} (hr : 0 ≤ r) (hb : ∀ t ≥ 0, |f t| ≤ M) :
    |massAverage f r| ≤ M / 2 := by
  have h := massAverage_difference_bound hf (continuousOn_const (c := (0 : ℝ)))
    hr (show r ∈ Icc 0 r from ⟨hr, le_rfl⟩) (fun t ht => by simpa using hb t ht.1)
  simpa [massAverage, radialMass] using h

theorem actual_source_average_negative {s : ℝ} (sol : Solution s) {r : ℝ}
    (hr : 0 ≤ r) :
    massAverage (fun t => -Real.exp (sol.v t)) r < 0 ∧
    massAverage (fun t => -Real.exp (sol.u t)) r < 0 := by
  by_cases hz : r = 0
  · subst r
    simp only [massAverage_zero]
    constructor
    · exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _)) (by norm_num)
    · exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _)) (by norm_num)
  have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  have hu := sol.negative_equation_u.slope_pos hp (fun t _ => Real.exp_pos (sol.v t))
  have hv := sol.negative_equation_v.slope_pos hp (fun t _ => Real.exp_pos (sol.u t))
  have hfu := sol.equation_u.flux hr
  have hfv := sol.equation_v.flux hr
  rw [massAverage_pos hp, massAverage_pos hp, ← hfu, ← hfv]
  constructor <;> apply div_neg_of_neg_of_pos <;> try positivity
  · exact mul_neg_of_pos_of_neg hp (neg_pos.mp hu)
  · exact mul_neg_of_pos_of_neg hp (neg_pos.mp hv)

theorem actual_source_average_bound {s : ℝ} (sol : Solution s) {r : ℝ}
    (hr : 0 ≤ r) :
    |massAverage (fun t => -Real.exp (sol.v t)) r| ≤ 1 / 2 ∧
    |massAverage (fun t => -Real.exp (sol.u t)) r| ≤ Real.exp s / 2 := by
  constructor
  · apply massAverage_abs_le sol.equation_u.continuous_source hr
    intro t ht
    rw [abs_neg, abs_of_pos (Real.exp_pos _)]
    simpa only [Real.exp_zero] using
      Real.exp_le_exp.mpr (sol.decrease_and_tendsto.2.2.1 t ht).2
  · apply massAverage_abs_le sol.equation_v.continuous_source hr
    intro t ht
    rw [abs_neg, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (sol.decrease_and_tendsto.2.2.1 t ht).1

/-- The literal translation Gram integrand, with actual spatial derivatives. -/
def translationGramIntegrand {s : ℝ} (sol : Solution s) (cu cv : ℝ)
    (e x : GramPlane) : ℝ :=
  Real.exp (equalProfile ‖x‖) * (inner ℝ x e / (8 + ‖x‖ ^ 2)) *
    (cu * fderiv ℝ (fun y : GramPlane => sol.u ‖y‖) x e +
      cv * fderiv ℝ (fun y : GramPlane => sol.v ‖y‖) x e)

theorem translationGramIntegrand_eq {s : ℝ} (sol : Solution s) (cu cv : ℝ)
    (e x : GramPlane) :
    translationGramIntegrand sol cu cv e x =
      Real.exp (equalProfile ‖x‖) * ((inner ℝ x e) ^ 2 / (8 + ‖x‖ ^ 2)) *
        (cu * massAverage (fun t => -Real.exp (sol.v t)) ‖x‖ +
          cv * massAverage (fun t => -Real.exp (sol.u t)) ‖x‖) := by
  rw [translationGramIntegrand,
    (sol.equation_u.radial_hasFDerivAt_massAverage sol.initial_du x).fderiv,
    (sol.equation_v.radial_hasFDerivAt_massAverage sol.initial_dv x).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

theorem translationGramIntegrand_nonpos {s : ℝ} (sol : Solution s)
    {cu cv : ℝ} (hcu : 0 ≤ cu) (hcv : 0 ≤ cv) (e x : GramPlane) :
    translationGramIntegrand sol cu cv e x ≤ 0 := by
  rw [translationGramIntegrand_eq]
  have ha := actual_source_average_negative sol (norm_nonneg x)
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hcu ha.1.le)
      (mul_nonpos_of_nonneg_of_nonpos hcv ha.2.le))

theorem translationGramIntegrand_negative_at_unit {s : ℝ} (sol : Solution s)
    {cu cv : ℝ} (hcu : 0 < cu) (hcv : 0 < cv) {e : GramPlane} (he : ‖e‖ = 1) :
    translationGramIntegrand sol cu cv e e < 0 := by
  rw [translationGramIntegrand_eq, real_inner_self_eq_norm_sq, he]
  have ha := actual_source_average_negative sol (by norm_num : (0 : ℝ) ≤ 1)
  exact mul_neg_of_pos_of_neg (by positivity)
    (add_neg (mul_neg_of_pos_of_neg hcu ha.1) (mul_neg_of_pos_of_neg hcv ha.2))

end RadialPower.LinearInverse
