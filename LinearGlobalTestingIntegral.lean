import LinearGlobalTestingInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set MeasureTheory RadialShooting
open scoped BigOperators
noncomputable section
namespace RadialPower.LinearInverse
open ProjectionCell ProjectedLinear

/-- The actual finite sum of multiplier weights can be paired with the
actual cutoff translation test by a genuine integrable finite sum. -/
theorem global_testing_integral_action {n : ℕ} {p κ : ℝ}
    (hp : 0 < p) (hκ : 0 < κ) (t ell : Fin n → ℝ)
    (a : ∀ i, PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t i/p))
    {χ : ℝ → ℝ} (hχ : Continuous χ) {B R : ℝ} (hB : ∀ r, |χ r| ≤ B)
    (hcut : ∀ r, R ≤ r → χ r = 0) (Ω : Set GramPlane) (ξ : Fin n → GramPlane)
    (hball : ∀ i, Metric.ball (ξ i) R ⊆ Ω)
    (hdis : Pairwise (fun i j => Disjoint (Metric.ball (ξ i) R) (Metric.ball (ξ j) R)))
    (c : Fin n × Fin 2 → ℝ) (i : Fin n × Fin 2) :
    (∫ x in Ω, (∑ j : Fin n × Fin 2, c j * translationTestingWeight χ
      (Real.exp (-(p*concentrationRate κ+ell j.1))) (ξ j.1) j.2 x) *
        physicalTranslationTest (a i.1) χ (p*concentrationRate κ+ell i.1) (ξ i.1) i.2 x) =
      actualFiniteGramEntry p κ (t i.1) (ell i.1) (a i.1) χ 0 0 * c i := by
  classical
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    exact global_testing_matrix_action hp hκ t ell a hcut Ω ξ hball hdis c i
  · intro j _
    exact (global_physical_testing_integrable hp hκ t ell a hχ hB hcut Ω ξ hdis j i).const_mul (c j)

theorem global_physical_testing_integral_uniform_inverse {k₀ k₁ E : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hE : 0 ≤ E)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ0 : χ 0 = 1)
    {B R : ℝ} (hB : ∀ r, |χ r| ≤ B) (hcut : ∀ r, R ≤ r → χ r = 0) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ (n : ℕ) (p κ : ℝ),
      P ≤ p → κ ∈ Icc k₀ k₁ → ∀ t ell : Fin n → ℝ,
      (∀ i, |t i| ≤ E) → (∀ i, |ell i| ≤ E) →
      ∀ a : ∀ i, PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t i/p),
      ∀ (Ω : Set GramPlane) (ξ : Fin n → GramPlane),
      (∀ i, Metric.ball (ξ i) R ⊆ Ω) →
      Pairwise (fun i j => Disjoint (Metric.ball (ξ i) R) (Metric.ball (ξ j) R)) →
      ∀ b : Fin n × Fin 2 → ℝ, ∃! c : Fin n × Fin 2 → ℝ,
        (∀ i, (∫ x in Ω, (∑ j : Fin n × Fin 2, c j * translationTestingWeight χ
          (Real.exp (-(p*concentrationRate κ+ell j.1))) (ξ j.1) j.2 x) *
            physicalTranslationTest (a i.1) χ (p*concentrationRate κ+ell i.1)
              (ξ i.1) i.2 x)=b i) ∧ (∑ i, |c i|) ≤ C*(∑ i, |b i|) := by
  obtain ⟨P,C,hP,hC,hi⟩ := global_physical_testing_uniform_inverse hk₀ hk hE hχ hχ0 hB hcut
  refine ⟨P,C,hP,hC,?_⟩
  intro n p κ hp hκ t ell ht hell a Ω ξ hball hdis b
  have hh := hi n p κ hp hκ t ell ht hell a Ω ξ hball hdis b
  simpa only [global_testing_integral_action (hP.trans_le hp) (hk₀.trans_le hκ.1)
    t ell a hχ hB hcut Ω ξ hball hdis,
    global_testing_matrix_action (hP.trans_le hp) (hk₀.trans_le hκ.1)
    t ell a hcut Ω ξ hball hdis] using hh

end RadialPower.LinearInverse
