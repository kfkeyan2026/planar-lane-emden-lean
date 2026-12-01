import LinearGlobalTestingIntegral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set MeasureTheory RadialShooting
open scoped BigOperators
noncomputable section
namespace RadialPower.LinearInverse
open ProjectionCell ProjectedLinear

theorem global_testing_product_integrable {n : ℕ} {p κ : ℝ}
    (hp : 0 < p) (hκ : 0 < κ) (t ell : Fin n → ℝ)
    (a : ∀ i, PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t i/p))
    {χ : ℝ → ℝ} (hχ : Continuous χ) {B R : ℝ} (hB : ∀ r, |χ r| ≤ B)
    (hcut : ∀ r, R ≤ r → χ r = 0) (Ω : Set GramPlane) (ξ : Fin n → GramPlane)
    (hdis : Pairwise (fun i j => Disjoint (Metric.ball (ξ i) R) (Metric.ball (ξ j) R)))
    (c : Fin n × Fin 2 → ℝ) (i : Fin n × Fin 2) :
    IntegrableOn (fun x => (∑ j : Fin n × Fin 2, c j * translationTestingWeight χ
      (Real.exp (-(p*concentrationRate κ+ell j.1))) (ξ j.1) j.2 x) *
        physicalTranslationTest (a i.1) χ (p*concentrationRate κ+ell i.1) (ξ i.1) i.2 x) Ω := by
  classical
  simp_rw [Finset.sum_mul,mul_assoc]
  exact integrable_finsetSum _ (fun j _ =>
    (global_physical_testing_integrable hp hκ t ell a hχ hB hcut Ω ξ hdis j i).const_mul (c j))

theorem negative_diagonal_sum_bound {ι : Type*} [Fintype ι]
    {g : ι → ℝ} {d : ℝ} (hd : 0 < d) (hg : ∀ i, g i ≤ -d) (c : ι → ℝ) :
    (∑ i, |c i|) ≤ (1/d)*(∑ i, |g i*c i|) := by
  classical
  have he (i : ι) : |c i| ≤ (1/d)*|g i*c i| := by
    have ha : d ≤ |g i| := by
      rw [abs_of_neg ((hg i).trans_lt (neg_neg_of_pos hd))]
      linarith [hg i]
    rw [one_div,← div_eq_inv_mul]
    apply (le_div_iff₀ hd).mpr
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg (c i))]
  calc
    _ ≤ ∑ i, (1/d)*|g i*c i| := Finset.sum_le_sum (fun i _ => he i)
    _ = _ := (Finset.mul_sum ..).symm

/-- Direct coercivity for every coefficient vector, expressed entirely by
the actual original-domain testing integrals. No a priori coefficient
bound, equation RHS, or restriction to preselected solutions is assumed. -/
theorem global_physical_multiplier_uniform_bound {k₀ k₁ E : ℝ}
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
      ∀ c : Fin n × Fin 2 → ℝ,
        (∑ i, |c i|) ≤ C*(∑ i : Fin n × Fin 2, |∫ x in Ω,
          (∑ j : Fin n × Fin 2, c j * translationTestingWeight χ
            (Real.exp (-(p*concentrationRate κ+ell j.1))) (ξ j.1) j.2 x) *
            physicalTranslationTest (a i.1) χ (p*concentrationRate κ+ell i.1)
              (ξ i.1) i.2 x|) := by
  obtain ⟨P,d,hP,hd,hi⟩ := actual_finite_gram_uniform_inverse hk₀ hk hE hχ hχ0 hB
  refine ⟨P,1/d,hP,by positivity,?_⟩
  intro n p κ hp hκ t ell ht hell a Ω ξ hball hdis c
  have hneg (i : Fin n × Fin 2) :
      actualFiniteGramEntry p κ (t i.1) (ell i.1) (a i.1) χ 0 0 ≤ -d :=
    (hi p κ (t i.1) (ell i.1) hp hκ (ht i.1) (hell i.1) (a i.1)).1
  simp_rw [global_testing_integral_action (hP.trans_le hp) (hk₀.trans_le hκ.1)
    t ell a hχ hB hcut Ω ξ hball hdis]
  exact negative_diagonal_sum_bound hd hneg c

end RadialPower.LinearInverse
