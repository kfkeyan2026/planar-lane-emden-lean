import LinearActualGramInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory RadialShooting
noncomputable section
namespace RadialPower.LinearInverse
open ProjectionCell

def physicalDomainGramMatrix (p κ t ell : ℝ)
    (a : PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t/p))
    (χ : ℝ → ℝ) (Ω : Set GramPlane) (ξ : GramPlane) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => ∫ x in Ω, physicalTranslationTestingIntegrand a χ
    (p*concentrationRate κ+ell) ξ i j x

theorem physicalDomainGramMatrix_eq {p κ t ell : ℝ}
    (a : PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t/p))
    (hp : 0 < p) (hκ : 0 < κ) {χ : ℝ → ℝ} {R : ℝ}
    (hcut : ∀ r, R ≤ r → χ r = 0) (Ω : Set GramPlane) (ξ : GramPlane)
    (hball : Metric.ball ξ R ⊆ Ω) :
    physicalDomainGramMatrix p κ t ell a χ Ω ξ = actualFiniteGramMatrix p κ t ell a χ := by
  ext i j
  exact physical_testing_domain_integral_eq a hp hκ hcut _ _ hball i j

/-- Actual original-domain physical blocks have a common inverse bound.
The scale, amplitudes, profile and both cutoff factors are literal. -/
theorem actual_physical_gram_uniform_inverse {k₀ k₁ E : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hE : 0 ≤ E)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ0 : χ 0 = 1) {B : ℝ} (hB : ∀ r, |χ r| ≤ B)
    {R : ℝ} (hcut : ∀ r, R ≤ r → χ r = 0) :
    ∃ P c : ℝ, 0 < P ∧ 0 < c ∧ ∀ p κ t ell : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
      |t| ≤ E → |ell| ≤ E →
      ∀ a : PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t/p),
      ∀ Ω : Set GramPlane, ∀ ξ : GramPlane, Metric.ball ξ R ⊆ Ω →
      (∀ i j, IntegrableOn (physicalTranslationTestingIntegrand a χ
        (p*concentrationRate κ+ell) ξ i j) Ω) ∧
      Function.Bijective (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
        (physicalDomainGramMatrix p κ t ell a χ Ω ξ)) ∧
      ∀ y : GramPlane, ∃! x : GramPlane,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)
          (physicalDomainGramMatrix p κ t ell a χ Ω ξ) x = y ∧ ‖x‖ ≤ (2/c)*‖y‖ := by
  obtain ⟨P,c,hP,hc,hi⟩ := actual_finite_gram_uniform_inverse hk₀ hk hE hχ hχ0 hB
  refine ⟨P,c,hP,hc,?_⟩
  intro p κ t ell hp hκ ht hell a Ω ξ hball
  have hp0 : 0 < p := hP.trans_le hp
  have hk0 : 0 < κ := hk₀.trans_le hκ.1
  have he := physicalDomainGramMatrix_eq (ell := ell) a hp0 hk0 hcut Ω ξ hball
  refine ⟨fun i j => physical_testing_domain_integrable a hp0 hk0 Ω hχ hB _ ξ i j,?_⟩
  rw [he]
  exact (hi p κ t ell hp hκ ht hell a).2

end RadialPower.LinearInverse
