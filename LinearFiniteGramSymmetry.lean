import LinearActualGramLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory RadialShooting
noncomputable section
namespace RadialPower.LinearInverse

theorem finite_gram_cutoff_offDiagonal {p q s : ℝ} (a : PowerSolution p q s)
    (χ : ℝ → ℝ) (δ cu cv : ℝ) :
    (∫ x : GramPlane, (χ (δ*‖x‖))^2 * finiteTranslationGramEntry a cu cv 0 1 x) = 0 := by
  have he := MeasureTheory.integral_comp gramCoordinateReflection
    (fun x : GramPlane => (χ (δ*‖x‖))^2 * finiteTranslationGramEntry a cu cv 0 1 x)
  have ho (x : GramPlane) : (χ (δ*‖gramCoordinateReflection x‖))^2 *
      finiteTranslationGramEntry a cu cv 0 1 (gramCoordinateReflection x) =
        -((χ (δ*‖x‖))^2 * finiteTranslationGramEntry a cu cv 0 1 x) := by
    simp only [finiteTranslationGramEntry_eq,gramCoordinateReflection.norm_map,
      (gramCoordinateReflection_values x).1,(gramCoordinateReflection_values x).2]
    ring
  simp_rw [ho] at he
  rw [integral_neg] at he
  linarith

theorem finite_gram_cutoff_diagonals {p q s : ℝ} (a : PowerSolution p q s)
    (χ : ℝ → ℝ) (δ cu cv : ℝ) :
    (∫ x : GramPlane, (χ (δ*‖x‖))^2 * finiteTranslationGramEntry a cu cv 1 1 x) =
      ∫ x : GramPlane, (χ (δ*‖x‖))^2 * finiteTranslationGramEntry a cu cv 0 0 x := by
  have he := MeasureTheory.integral_comp gramCoordinateSwap
    (fun x : GramPlane => (χ (δ*‖x‖))^2 * finiteTranslationGramEntry a cu cv 0 0 x)
  have ho (x : GramPlane) : (χ (δ*‖gramCoordinateSwap x‖))^2 *
      finiteTranslationGramEntry a cu cv 0 0 (gramCoordinateSwap x) =
        (χ (δ*‖x‖))^2 * finiteTranslationGramEntry a cu cv 1 1 x := by
    simp only [finiteTranslationGramEntry_eq,gramCoordinateSwap.norm_map,(gramCoordinateSwap_values x).1]
  simpa only [ho] using he

theorem finite_gram_cutoff_all_entries {p q s : ℝ} (a : PowerSolution p q s)
    (χ : ℝ → ℝ) (δ cu cv : ℝ) (i j : Fin 2) :
    (∫ x : GramPlane, (χ (δ*‖x‖))^2 * finiteTranslationGramEntry a cu cv i j x) =
      if i=j then (∫ x : GramPlane, (χ (δ*‖x‖))^2 * finiteTranslationGramEntry a cu cv 0 0 x) else 0 := by
  fin_cases i <;> fin_cases j
  · simp
  · simp only [Fin.zero_eta,Fin.mk_one,Fin.zero_ne_one,ite_false]
    exact finite_gram_cutoff_offDiagonal a χ δ cu cv
  · change (∫ x : GramPlane, (χ (δ*‖x‖))^2 * finiteTranslationGramEntry a cu cv 1 0 x) = 0
    have he (x : GramPlane) : finiteTranslationGramEntry a cu cv 1 0 x =
        finiteTranslationGramEntry a cu cv 0 1 x := by
      simp only [finiteTranslationGramEntry_eq,mul_comm (x 1) (x 0)]
    simp_rw [he]
    exact finite_gram_cutoff_offDiagonal a χ δ cu cv
  · simp only [ite_true]
    exact finite_gram_cutoff_diagonals a χ δ cu cv

end RadialPower.LinearInverse
