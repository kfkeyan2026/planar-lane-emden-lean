import LinearTranslationGramEntries

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set MeasureTheory PlanarRadial RadialShooting
noncomputable section

namespace RadialPower.LinearInverse

def gramCoordinateReflection : GramPlane ≃ₗᵢ[ℝ] GramPlane :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i : Fin 2 =>
    if i = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

def gramCoordinateSwap : GramPlane ≃ₗᵢ[ℝ] GramPlane :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)

theorem gramCoordinateReflection_values (x : GramPlane) :
    gramCoordinateReflection x 0 = -x 0 ∧ gramCoordinateReflection x 1 = x 1 := by
  constructor <;> rfl

theorem gramCoordinateSwap_values (x : GramPlane) :
    gramCoordinateSwap x 0 = x 1 ∧ gramCoordinateSwap x 1 = x 0 := by
  constructor <;> rfl

theorem translationGramEntryIntegrand_symm {s : ℝ} (sol : Solution s) (cu cv : ℝ)
    (i j : Fin 2) (x : GramPlane) :
    translationGramEntryIntegrand sol cu cv i j x = translationGramEntryIntegrand sol cu cv j i x := by
  simp only [translationGramEntryIntegrand_eq, mul_comm (x i) (x j)]

/-- Genuine volume-preserving reflection makes the mixed entry odd. -/
theorem translationGram_offDiagonal_zero {s : ℝ} (sol : Solution s) (cu cv : ℝ) :
    (∫ x : GramPlane, translationGramEntryIntegrand sol cu cv 0 1 x) = 0 := by
  have he := MeasureTheory.integral_comp gramCoordinateReflection
    (translationGramEntryIntegrand sol cu cv 0 1)
  have ho (x : GramPlane) :
      translationGramEntryIntegrand sol cu cv 0 1 (gramCoordinateReflection x) =
        -translationGramEntryIntegrand sol cu cv 0 1 x := by
    simp only [translationGramEntryIntegrand_eq, gramCoordinateReflection.norm_map,
      (gramCoordinateReflection_values x).1, (gramCoordinateReflection_values x).2]
    ring
  simp_rw [ho] at he
  rw [integral_neg] at he
  linarith

/-- Genuine volume-preserving coordinate interchange identifies the diagonals. -/
theorem translationGram_diagonals_equal {s : ℝ} (sol : Solution s) (cu cv : ℝ) :
    (∫ x : GramPlane, translationGramEntryIntegrand sol cu cv 1 1 x) =
      ∫ x : GramPlane, translationGramEntryIntegrand sol cu cv 0 0 x := by
  have he := MeasureTheory.integral_comp gramCoordinateSwap
    (translationGramEntryIntegrand sol cu cv 0 0)
  have ho (x : GramPlane) :
      translationGramEntryIntegrand sol cu cv 0 0 (gramCoordinateSwap x) =
        translationGramEntryIntegrand sol cu cv 1 1 x := by
    simp only [translationGramEntryIntegrand_eq, gramCoordinateSwap.norm_map,
      (gramCoordinateSwap_values x).1]
  simpa only [ho] using he

theorem translationGram_all_entries {s : ℝ} (sol : Solution s) (cu cv : ℝ) (i j : Fin 2) :
    (∫ x : GramPlane, translationGramEntryIntegrand sol cu cv i j x) =
      if i = j then (∫ x : GramPlane, translationGramIntegrand sol cu cv
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) x) else 0 := by
  fin_cases i <;> fin_cases j
  · simp only [ite_true, translationGramEntryIntegrand_diag]
    rfl
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.zero_ne_one, ite_false]
    exact translationGram_offDiagonal_zero sol cu cv
  · change (∫ x : GramPlane, translationGramEntryIntegrand sol cu cv 1 0 x) = 0
    simp_rw [translationGramEntryIntegrand_symm sol cu cv 1 0]
    exact translationGram_offDiagonal_zero sol cu cv
  · simp only [ite_true]
    change (∫ x : GramPlane, translationGramEntryIntegrand sol cu cv 1 1 x) = _
    rw [translationGram_diagonals_equal]
    simp only [translationGramEntryIntegrand_diag]

def canonicalTranslationGramMatrix (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => ∫ x : GramPlane, translationGramEntryIntegrand
    (globalSolution (massRatioParameter globalSolution κ))
    (translationCoefficientU κ) (translationCoefficientV κ) i j x

theorem canonicalTranslationGramMatrix_eq (κ : ℝ) :
    canonicalTranslationGramMatrix κ = canonicalTranslationGram κ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  change (∫ x : GramPlane, translationGramEntryIntegrand _ _ _ i j x) = _
  rw [translationGram_all_entries]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rfl

theorem canonicalTranslationGramMatrix_entries_integrable {κ : ℝ} (hκ : 0 < κ)
    (i j : Fin 2) :
    Integrable (fun x : GramPlane => translationGramEntryIntegrand
      (globalSolution (massRatioParameter globalSolution κ))
      (translationCoefficientU κ) (translationCoefficientV κ) i j x) :=
  translationGramEntryIntegrand_integrable _ (div_pos (Real.exp_pos _) hκ).le
    (Real.exp_pos _).le i j

end RadialPower.LinearInverse
