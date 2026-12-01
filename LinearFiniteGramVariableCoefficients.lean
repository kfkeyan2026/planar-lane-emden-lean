import LinearFiniteGramCutoffLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower.LinearInverse

theorem finite_gram_cutoff_integrable {p q s : ℝ} (a : PowerSolution p q s)
    (hp : 0 < p) (hq : 0 < q) {χ : ℝ → ℝ} (hχ : Continuous χ)
    {B : ℝ} (hB : ∀ r, |χ r| ≤ B) (δ : ℝ)
    {cu cv : ℝ} (hcu : 0 ≤ cu) (hcv : 0 ≤ cv) (i j : Fin 2) :
    Integrable (fun x : GramPlane => (χ (δ*‖x‖))^2 * finiteTranslationGramEntry a cu cv i j x) := by
  have hi := finiteTranslationGramEntry_integrable a hp hq hcu hcv i j
  apply (hi.norm.const_mul (B^2)).mono'
    ((((hχ.comp (continuous_const.mul continuous_norm)).pow 2).mul
      (finiteTranslationGramEntry_continuous a cu cv i j)).aestronglyMeasurable)
  apply ae_of_all
  intro x
  change ‖(χ (δ*‖x‖))^2 * finiteTranslationGramEntry a cu cv i j x‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB (δ*‖x‖)) 2

theorem finite_gram_cutoff_integral_linear {p q s : ℝ} (a : PowerSolution p q s)
    (hp : 0 < p) (hq : 0 < q) {χ : ℝ → ℝ} (hχ : Continuous χ)
    {B : ℝ} (hB : ∀ r, |χ r| ≤ B) (δ cu cv : ℝ) (i j : Fin 2) :
    (∫ x : GramPlane, (χ (δ*‖x‖))^2 * finiteTranslationGramEntry a cu cv i j x) =
      cu*(∫ x : GramPlane, (χ (δ*‖x‖))^2 * finiteTranslationGramEntry a 1 0 i j x) +
      cv*(∫ x : GramPlane, (χ (δ*‖x‖))^2 * finiteTranslationGramEntry a 0 1 i j x) := by
  have hu := finite_gram_cutoff_integrable a hp hq hχ hB δ
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 0) i j
  have hv := finite_gram_cutoff_integrable a hp hq hχ hB δ
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1) i j
  have he (x : GramPlane) : (χ (δ*‖x‖))^2 * finiteTranslationGramEntry a cu cv i j x =
      cu*((χ (δ*‖x‖))^2 * finiteTranslationGramEntry a 1 0 i j x) +
      cv*((χ (δ*‖x‖))^2 * finiteTranslationGramEntry a 0 1 i j x) := by
    simp only [finiteTranslationGramEntry]
    ring
  simp_rw [he]
  rw [integral_add (hu.const_mul cu) (hv.const_mul cv),integral_const_mul,integral_const_mul]

theorem entire_gram_entry_integral_linear {s : ℝ} (b : RadialShooting.Solution s)
    (cu cv : ℝ) (i j : Fin 2) :
    (∫ x : GramPlane, translationGramEntryIntegrand b cu cv i j x) =
      cu*(∫ x : GramPlane, translationGramEntryIntegrand b 1 0 i j x) +
      cv*(∫ x : GramPlane, translationGramEntryIntegrand b 0 1 i j x) := by
  have hu := translationGramEntryIntegrand_integrable b (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 0) i j
  have hv := translationGramEntryIntegrand_integrable b (by norm_num : (0 : ℝ) ≤ 0)
    (by norm_num : (0 : ℝ) ≤ 1) i j
  have he (x : GramPlane) : translationGramEntryIntegrand b cu cv i j x =
      cu*translationGramEntryIntegrand b 1 0 i j x + cv*translationGramEntryIntegrand b 0 1 i j x := by
    simp only [translationGramEntryIntegrand]
    ring
  simp_rw [he]
  rw [integral_add (hu.const_mul cu) (hv.const_mul cv),integral_const_mul,integral_const_mul]

theorem finite_gram_variable_coefficients_tendsto
    {p q s δ cu cv : ℕ → ℝ} {s₀ cu₀ cv₀ : ℝ}
    (a : ∀ n, PowerSolution (p n) (q n) (s n))
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hs : Tendsto s atTop (𝓝 s₀)) (hδ : Tendsto δ atTop (𝓝 0))
    (hcu : Tendsto cu atTop (𝓝 cu₀)) (hcv : Tendsto cv atTop (𝓝 cv₀))
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ0 : χ 0 = 1)
    {B : ℝ} (hB : ∀ r, |χ r| ≤ B) (i j : Fin 2) :
    Tendsto (fun n => ∫ x : GramPlane, (χ (δ n*‖x‖))^2 *
      finiteTranslationGramEntry (a n) (cu n) (cv n) i j x) atTop
      (𝓝 (∫ x : GramPlane, translationGramEntryIntegrand (globalSolution s₀) cu₀ cv₀ i j x)) := by
  have hu := finite_gram_cutoff_integral_tendsto a hp hq hs hδ hχ hχ0 hB
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 0) i j
  have hv := finite_gram_cutoff_integral_tendsto a hp hq hs hδ hχ hχ0 hB
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1) i j
  rw [entire_gram_entry_integral_linear]
  apply ((hcu.mul hu).add (hcv.mul hv)).congr'
  filter_upwards [hp.eventually (eventually_gt_atTop 0),hq.eventually (eventually_gt_atTop 0)] with n hpn hqn
  exact (finite_gram_cutoff_integral_linear (a n) hpn hqn hχ hB (δ n) (cu n) (cv n) i j).symm

end RadialPower.LinearInverse
