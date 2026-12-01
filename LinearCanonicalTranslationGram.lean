import LinearTranslationGramContinuity
import LinearGramStability

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower.LinearInverse

/-- Manuscript translation coefficient A_kappa / kappa. -/
def translationCoefficientU (κ : ℝ) : ℝ := Real.exp (1 / (1+κ)) / κ

/-- Manuscript translation coefficient B_kappa. -/
def translationCoefficientV (κ : ℝ) : ℝ := Real.exp (κ / (1+κ))

def canonicalTranslationGram (κ : ℝ) : ℝ :=
  ∫ x : GramPlane, translationGramIntegrand
    (globalSolution (massRatioParameter globalSolution κ))
    (translationCoefficientU κ) (translationCoefficientV κ)
    (EuclideanSpace.basisFun (Fin 2) ℝ 0) x

theorem canonicalTranslationGram_integrable_negative {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun x : GramPlane => translationGramIntegrand
      (globalSolution (massRatioParameter globalSolution κ))
      (translationCoefficientU κ) (translationCoefficientV κ)
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) x) ∧ canonicalTranslationGram κ < 0 := by
  have hu : 0 < translationCoefficientU κ := div_pos (Real.exp_pos _) hκ
  have hv : 0 < translationCoefficientV κ := Real.exp_pos _
  have he : ‖(EuclideanSpace.basisFun (Fin 2) ℝ 0 : GramPlane)‖ = 1 := by simp
  exact ⟨translationGramIntegrand_integrable _ hu.le hv.le he,
    translationGram_integral_negative _ hu hv he⟩

theorem canonicalTranslationGram_continuousAt {κ : ℝ} (hκ : 0 < κ) :
    ContinuousAt canonicalTranslationGram κ := by
  have he : ‖(EuclideanSpace.basisFun (Fin 2) ℝ 0 : GramPlane)‖ = 1 := by simp
  have hs := massRatioParameter_continuousAt globalSolution hκ
  have hu := (translationGram_integral_continuous globalSolution
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 0) he).continuousAt.comp hs
  have hv := (translationGram_integral_continuous globalSolution
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1) he).continuousAt.comp hs
  have hden : (1 : ℝ) + κ ≠ 0 := by positivity
  have hcu : ContinuousAt translationCoefficientU κ := by
    unfold translationCoefficientU
    exact (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.div (continuousAt_const.add continuousAt_id) hden)).div
        continuousAt_id hκ.ne'
  have hcv : ContinuousAt translationCoefficientV κ := by
    unfold translationCoefficientV
    exact Real.continuous_exp.continuousAt.comp
      (continuousAt_id.div (continuousAt_const.add continuousAt_id) hden)
  have hh := (hcu.mul hu).add (hcv.mul hv)
  convert hh using 1
  funext t
  exact translationGram_integral_linear _ _ _ he

/-- The actual normalized profiles give a common strictly negative diagonal
on every compact positive-ratio set; no Gram sign or continuity is supplied. -/
theorem canonicalTranslationGram_compact_gap {K : Set ℝ} (hK : IsCompact K)
    (hpos : K ⊆ Ioi 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ κ ∈ K, canonicalTranslationGram κ ≤ -c := by
  exact compact_negative_gap hK
    (fun κ hκ => (canonicalTranslationGram_continuousAt (hpos hκ)).continuousWithinAt)
    (fun κ hκ => (canonicalTranslationGram_integrable_negative (hpos hκ)).2)

/-- Stability for genuine finite-dimensional operator perturbations of the
actual translation Gram diagonal, with one compact-parameter constant. -/
theorem canonicalTranslationGram_uniform_stability
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set ℝ} (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ κ ∈ K, ∀ A : E →L[ℝ] E,
      ‖A - canonicalTranslationGram κ • ContinuousLinearMap.id ℝ E‖ ≤ c/2 →
      (∀ x : E, (c/2)*‖x‖ ≤ ‖A x‖) ∧ Function.Bijective A ∧
        ∀ y : E, ∃! x : E, A x = y ∧ ‖x‖ ≤ (2/c)*‖y‖ := by
  obtain ⟨c, hc, hg⟩ := canonicalTranslationGram_compact_gap hK hpos
  exact ⟨c, hc, fun κ hκ A hA => scalar_block_stability hc (hg κ hκ) A hA⟩

end RadialPower.LinearInverse
