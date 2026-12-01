import LinearTranslationGramIntegral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower.LinearInverse

theorem actual_source_average_continuous (family : ∀ s, Solution s) {r : ℝ} (hr : 0 ≤ r) :
    Continuous (fun s => massAverage (fun t => -Real.exp ((family s).v t)) r) ∧
    Continuous (fun s => massAverage (fun t => -Real.exp ((family s).u t)) r) := by
  by_cases hz : r = 0
  · subst r
    simp only [massAverage_zero, (family _).initial_u, (family _).initial_v]
    exact ⟨continuous_const, Real.continuous_exp.neg.div_const 2⟩
  · have hm := solution_family_flux_continuous family hr
    constructor
    · simpa only [massAverage, if_neg hz, abs_of_nonneg hr, radialMass, mul_neg,
        intervalIntegral.integral_neg, Pi.neg_apply, neg_div] using hm.1.neg.div_const (r^2)
    · simpa only [massAverage, if_neg hz, abs_of_nonneg hr, radialMass, mul_neg,
        intervalIntegral.integral_neg, Pi.neg_apply, neg_div] using hm.2.neg.div_const (r^2)

theorem translationGram_integral_continuous (family : ∀ s, Solution s)
    {cu cv : ℝ} (hcu : 0 ≤ cu) (hcv : 0 ≤ cv) {e : GramPlane} (he : ‖e‖ = 1) :
    Continuous (fun s => ∫ x : GramPlane, translationGramIntegrand (family s) cu cv e x) := by
  apply continuous_iff_continuousAt.mpr
  intro s₀
  have hW : Integrable (fun x : GramPlane => Real.exp (equalProfile ‖x‖)) :=
    entire_plane_radial_integrable_iff _ |>.mpr equalSolution_finite_mass.1
  apply tendsto_integral_filter_of_dominated_convergence
    (bound := fun x : GramPlane => ((cu + cv * Real.exp (s₀+1)) / 2) *
      Real.exp (equalProfile ‖x‖))
  · exact Eventually.of_forall (fun s =>
      (translationGramIntegrand_continuous (family s) cu cv e).aestronglyMeasurable)
  · filter_upwards [Iic_mem_nhds (show s₀ < s₀+1 by linarith)] with s hs
    exact ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs]
      apply (translationGramIntegrand_bound (family s) hcu hcv he x).trans
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact div_le_div_of_nonneg_right (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) hcv)) (by norm_num))
  · exact hW.const_mul _
  · apply ae_of_all
    intro x
    simp only [translationGramIntegrand_eq]
    have hc := actual_source_average_continuous family (norm_nonneg x)
    exact (continuous_const.mul ((continuous_const.mul hc.1).add
      (continuous_const.mul hc.2))).continuousAt

theorem translationGram_integral_linear {s : ℝ} (sol : Solution s) (cu cv : ℝ)
    {e : GramPlane} (he : ‖e‖ = 1) :
    (∫ x : GramPlane, translationGramIntegrand sol cu cv e x) =
      cu * (∫ x : GramPlane, translationGramIntegrand sol 1 0 e x) +
      cv * (∫ x : GramPlane, translationGramIntegrand sol 0 1 e x) := by
  have hu := translationGramIntegrand_integrable sol (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 0) he
  have hv := translationGramIntegrand_integrable sol (by norm_num : (0 : ℝ) ≤ 0)
    (by norm_num : (0 : ℝ) ≤ 1) he
  have hf (x : GramPlane) : translationGramIntegrand sol cu cv e x =
      cu * translationGramIntegrand sol 1 0 e x + cv * translationGramIntegrand sol 0 1 e x := by
    simp only [translationGramIntegrand]
    ring
  simp_rw [hf]
  rw [integral_add (hu.const_mul cu) (hv.const_mul cv), integral_const_mul, integral_const_mul]

end RadialPower.LinearInverse
