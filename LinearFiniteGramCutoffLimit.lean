import LinearFiniteGramLocalLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower.LinearInverse

theorem finite_gram_entry_tendsto
    {p q s : ℕ → ℝ} {s₀ : ℝ} (a : ∀ n, PowerSolution (p n) (q n) (s n))
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hs : Tendsto s atTop (𝓝 s₀)) {cu cv : ℝ} (hcu : 0 ≤ cu) (hcv : 0 ≤ cv)
    (i j : Fin 2) (x : GramPlane) :
    Tendsto (fun n => finiteTranslationGramEntry (a n) cu cv i j x) atTop
      (𝓝 (translationGramEntryIntegrand (globalSolution s₀) cu cv i j x)) := by
  let S := |s₀|+1
  have hS : 0 ≤ S := by dsimp [S]; positivity
  obtain ⟨δ,K,hδ,_hK,hbound⟩ := finite_gram_local_error S ‖x‖ hS (norm_nonneg x)
  have hpi : Tendsto (fun n => 1/p n) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hp
  have hqi : Tendsto (fun n => 1/q n) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hq
  have hsmall : ∀ᶠ n in atTop, 0 < p n ∧ 0 < q n ∧ 1/p n ≤ δ ∧ 1/q n ≤ δ ∧ |s n| ≤ S :=
    (hp.eventually (eventually_gt_atTop 0)).and
      ((hq.eventually (eventually_gt_atTop 0)).and
        ((hpi.eventually (Iic_mem_nhds hδ)).and
          ((hqi.eventually (Iic_mem_nhds hδ)).and
            (hs.abs.eventually (Iic_mem_nhds (by dsimp [S]; linarith))))))
  have hzero : Tendsto (fun n => ((cu+cv)*K*(1/p n+1/q n))*Real.exp (equalProfile ‖x‖))
      atTop (𝓝 0) := by
    simpa using ((hpi.add hqi).const_mul ((cu+cv)*K)).mul_const (Real.exp (equalProfile ‖x‖))
  have hdiff : Tendsto (fun n => finiteTranslationGramEntry (a n) cu cv i j x -
      translationGramEntryIntegrand (globalSolution (s n)) cu cv i j x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hzero
    filter_upwards [hsmall] with n hn
    rw [Real.norm_eq_abs]
    exact hbound (p n) (q n) (s n) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2
      (a n) (globalSolution (s n)) cu cv hcu hcv i j x le_rfl
  have hcont : Continuous (fun t => translationGramEntryIntegrand (globalSolution t) cu cv i j x) := by
    simp only [translationGramEntryIntegrand_eq]
    have hc := actual_source_average_continuous globalSolution (norm_nonneg x)
    exact continuous_const.mul ((continuous_const.mul hc.1).add (continuous_const.mul hc.2))
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hdiff.add (hcont.continuousAt.tendsto.comp hs)

/-- Genuine cutoff testing integrals converge. The two cutoff factors are
retained, corresponding to Q and to the cutoff translation test separately. -/
theorem finite_gram_cutoff_integral_tendsto
    {p q s δ : ℕ → ℝ} {s₀ : ℝ} (a : ∀ n, PowerSolution (p n) (q n) (s n))
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hs : Tendsto s atTop (𝓝 s₀)) (hδ : Tendsto δ atTop (𝓝 0))
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ0 : χ 0 = 1)
    {B : ℝ} (hB : ∀ r, |χ r| ≤ B)
    {cu cv : ℝ} (hcu : 0 ≤ cu) (hcv : 0 ≤ cv) (i j : Fin 2) :
    Tendsto (fun n => ∫ x : GramPlane, (χ (δ n*‖x‖))^2 *
      finiteTranslationGramEntry (a n) cu cv i j x) atTop
      (𝓝 (∫ x : GramPlane, translationGramEntryIntegrand (globalSolution s₀) cu cv i j x)) := by
  let S := |s₀|+1
  have hW : Integrable (fun x : GramPlane => Real.exp (equalProfile ‖x‖)) :=
    entire_plane_radial_integrable_iff _ |>.mpr equalSolution_finite_mass.1
  apply tendsto_integral_filter_of_dominated_convergence
    (bound := fun x : GramPlane => (B^2*((cu+cv*Real.exp S)/2))*Real.exp (equalProfile ‖x‖))
  · exact Eventually.of_forall (fun n =>
      (((hχ.comp (continuous_const.mul continuous_norm)).pow 2).mul
        (finiteTranslationGramEntry_continuous (a n) cu cv i j)).aestronglyMeasurable)
  · filter_upwards [hp.eventually (eventually_gt_atTop 0), hq.eventually (eventually_gt_atTop 0),
      hs.abs.eventually (Iic_mem_nhds (show |s₀| < S by dsimp [S]; linarith))] with n hpn hqn hsn
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hχB : (χ (δ n*‖x‖))^2 ≤ B^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB (δ n*‖x‖)) 2
    have hsB : s n ≤ S := (le_abs_self _).trans hsn
    calc
      _ ≤ B^2 * (((cu+cv*Real.exp (s n))/2)*Real.exp (equalProfile ‖x‖)) :=
        mul_le_mul hχB (finiteTranslationGramEntry_bound (a n) hpn hqn hcu hcv i j x)
          (abs_nonneg _) (sq_nonneg B)
      _ ≤ B^2 * (((cu+cv*Real.exp S)/2)*Real.exp (equalProfile ‖x‖)) := by
        gcongr
      _ = _ := by ring
  · exact hW.const_mul _
  · apply ae_of_all
    intro x
    have hc : Tendsto (fun n => χ (δ n*‖x‖)) atTop (𝓝 1) := by
      simpa only [Function.comp_def,zero_mul,hχ0] using hχ.continuousAt.tendsto.comp (hδ.mul_const ‖x‖)
    simpa only [one_pow,one_mul] using (hc.pow 2).mul
      (finite_gram_entry_tendsto a hp hq hs hcu hcv i j x)

end RadialPower.LinearInverse
