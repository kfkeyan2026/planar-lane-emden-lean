import LinearActualGramUniform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open Set Filter MeasureTheory RadialShooting
open scoped Topology

noncomputable section

namespace RadialPower.LinearInverse

open ProjectionCell

def actualSingleCutoffGramEntry (p κ t ell : ℝ)
    (a : PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t/p))
    (χ : ℝ → ℝ) (i j : Fin 2) : ℝ :=
  ∫ x : GramPlane, χ (Real.exp (-(p*concentrationRate κ+ell))*‖x‖) *
    finiteTranslationGramEntry a (amplitudeU p (κ*p) (p*concentrationRate κ+ell)/κ)
      (amplitudeV p (κ*p) (p*concentrationRate κ+ell)) i j x

theorem actualSingleCutoffGramEntry_eq_actualFiniteGramEntry
    (p κ t ell : ℝ)
    (a : PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t/p))
    (χ : ℝ → ℝ) (hχnonneg : ∀ r, 0 ≤ χ r) (i j : Fin 2) :
    actualSingleCutoffGramEntry p κ t ell a χ i j =
      actualFiniteGramEntry p κ t ell a (fun r => Real.sqrt (χ r)) i j := by
  unfold actualSingleCutoffGramEntry actualFiniteGramEntry
  apply integral_congr_ae
  filter_upwards with x
  exact congrArg
    (fun z : ℝ =>
      z * finiteTranslationGramEntry a
        (amplitudeU p (κ*p) (p*concentrationRate κ+ell)/κ)
        (amplitudeV p (κ*p) (p*concentrationRate κ+ell)) i j x)
    (Real.sq_sqrt
      (hχnonneg (Real.exp (-(p*concentrationRate κ+ell))*‖x‖))).symm

/-- A common large-p threshold for the actual single-cutoff Gram entries,
uniform over the compact parameter set and all actual finite solutions. -/
theorem actual_single_cutoff_gram_uniform_entry {k₀ k₁ E : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hE : 0 ≤ E)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ0 : χ 0 = 1)
    (hχ01 : ∀ r, χ r ∈ Icc (0 : ℝ) 1)
    (i j : Fin 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℝ, 0 < P ∧ ∀ p κ t ell : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
      |t| ≤ E → |ell| ≤ E →
      ∀ a : PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t/p),
      |actualSingleCutoffGramEntry p κ t ell a χ i j -
        (if i=j then canonicalTranslationGram κ else 0)| ≤ ε := by
  have hsqrt : Continuous (fun r => Real.sqrt (χ r)) :=
    Real.continuous_sqrt.comp hχ
  have hsqrt0 : Real.sqrt (χ 0) = 1 := by
    rw [hχ0, Real.sqrt_one]
  have hsqrt_bound : ∀ r, |Real.sqrt (χ r)| ≤ (1 : ℝ) := by
    intro r
    rw [abs_of_nonneg (Real.sqrt_nonneg (χ r))]
    have hsq := Real.sq_sqrt (hχ01 r).1
    have hupper := (hχ01 r).2
    have hnonneg := Real.sqrt_nonneg (χ r)
    nlinarith
  obtain ⟨P, hP, he⟩ :=
    actual_finite_gram_uniform_entry hk₀ hk hE
      hsqrt hsqrt0 hsqrt_bound i j hε
  refine ⟨P, hP, ?_⟩
  intro p κ t ell hp hκ ht hell a
  rw [actualSingleCutoffGramEntry_eq_actualFiniteGramEntry
    p κ t ell a χ (fun r => (hχ01 r).1) i j]
  exact he p κ t ell hp hκ ht hell a

end RadialPower.LinearInverse
