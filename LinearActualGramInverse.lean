import LinearActualGramUniform
import LinearFiniteGramSymmetry
import Mathlib.Analysis.CStarAlgebra.Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory RadialShooting
noncomputable section
namespace RadialPower.LinearInverse

def actualFiniteGramMatrix (p κ t ell : ℝ)
    (a : PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t/p))
    (χ : ℝ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := actualFiniteGramEntry p κ t ell a χ

theorem actualFiniteGramMatrix_eq (p κ t ell : ℝ)
    (a : PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t/p)) (χ : ℝ → ℝ) :
    actualFiniteGramMatrix p κ t ell a χ =
      actualFiniteGramEntry p κ t ell a χ 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  change (∫ x : GramPlane, _ * finiteTranslationGramEntry a _ _ i j x) = _
  rw [finite_gram_cutoff_all_entries]
  simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  rfl

theorem actualFiniteGramMatrix_operator_eq (p κ t ell : ℝ)
    (a : PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t/p)) (χ : ℝ → ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) (actualFiniteGramMatrix p κ t ell a χ) =
      actualFiniteGramEntry p κ t ell a χ 0 0 • ContinuousLinearMap.id ℝ GramPlane := by
  rw [actualFiniteGramMatrix_eq,map_smul,map_one]
  rfl

/-- Genuine compact-uniform invertibility of the actual finite testing
matrix. Neither matrix convergence nor a perturbation bound is assumed. -/
theorem actual_finite_gram_uniform_inverse {k₀ k₁ E : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hE : 0 ≤ E)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ0 : χ 0 = 1) {B : ℝ} (hB : ∀ r, |χ r| ≤ B) :
    ∃ P c : ℝ, 0 < P ∧ 0 < c ∧ ∀ p κ t ell : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
      |t| ≤ E → |ell| ≤ E →
      ∀ a : PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t/p),
      actualFiniteGramEntry p κ t ell a χ 0 0 ≤ -c ∧
      Function.Bijective (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) (actualFiniteGramMatrix p κ t ell a χ)) ∧
      ∀ y : GramPlane, ∃! x : GramPlane,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) (actualFiniteGramMatrix p κ t ell a χ) x = y ∧
          ‖x‖ ≤ (2/c)*‖y‖ := by
  obtain ⟨c,hc,hgap⟩ := canonicalTranslationGram_compact_gap isCompact_Icc
    (show Icc k₀ k₁ ⊆ Ioi 0 from fun _ hx => hk₀.trans_le hx.1)
  obtain ⟨P,hP,he⟩ := actual_finite_gram_uniform_entry hk₀ hk hE hχ hχ0 hB 0 0 (half_pos hc)
  refine ⟨P,c/2,hP,half_pos hc,?_⟩
  intro p κ t ell hp hκ ht hell a
  have hnear := he p κ t ell hp hκ ht hell a
  simp only [ite_true] at hnear
  have hneg : actualFiniteGramEntry p κ t ell a χ 0 0 ≤ -(c/2) := by
    have hh := (abs_le.mp hnear).2
    linarith [hgap κ hκ]
  have hi := scalar_block_stability (half_pos hc) hneg
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) (actualFiniteGramMatrix p κ t ell a χ))
    (by rw [actualFiniteGramMatrix_operator_eq,sub_self,norm_zero]; positivity)
  exact ⟨hneg,hi.2⟩

end RadialPower.LinearInverse
