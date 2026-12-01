import LinearGlobalTestingMatrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set MeasureTheory RadialShooting
open scoped BigOperators
noncomputable section
namespace RadialPower.LinearInverse

theorem global_testing_matrix_action {n : ℕ} {p κ : ℝ}
    (hp : 0 < p) (hκ : 0 < κ) (t ell : Fin n → ℝ)
    (a : ∀ i, PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t i/p))
    {χ : ℝ → ℝ} {R : ℝ} (hcut : ∀ r, R ≤ r → χ r = 0)
    (Ω : Set GramPlane) (ξ : Fin n → GramPlane)
    (hball : ∀ i, Metric.ball (ξ i) R ⊆ Ω)
    (hdis : Pairwise (fun i j => Disjoint (Metric.ball (ξ i) R) (Metric.ball (ξ j) R)))
    (c : Fin n × Fin 2 → ℝ) (i : Fin n × Fin 2) :
    (∑ j, c j * globalPhysicalTestingMatrix p κ t ell a χ Ω ξ j i) =
      actualFiniteGramEntry p κ (t i.1) (ell i.1) (a i.1) χ 0 0 * c i := by
  classical
  simp_rw [global_physical_testing_matrix_eq hp hκ t ell a hcut Ω ξ hball hdis]
  simp [mul_comm]

theorem negative_diagonal_system_unique {ι : Type*} [Fintype ι]
    {g : ι → ℝ} {d : ℝ} (hd : 0 < d) (hg : ∀ i, g i ≤ -d) (b : ι → ℝ) :
    ∃! c : ι → ℝ, (∀ i, g i*c i=b i) ∧
      (∑ i, |c i|) ≤ (1/d)*(∑ i, |b i|) := by
  classical
  have hgn (i : ι) : g i ≠ 0 := ne_of_lt ((hg i).trans_lt (neg_neg_of_pos hd))
  have hbound (c : ι → ℝ) (he : ∀ i, g i*c i=b i) :
      (∑ i, |c i|) ≤ (1/d)*(∑ i, |b i|) := by
    have hb (i : ι) : |c i| ≤ (1/d)*|b i| := by
      have ha : d ≤ |g i| := by
        rw [abs_of_neg ((hg i).trans_lt (neg_neg_of_pos hd))]
        linarith [hg i]
      have he' := congrArg abs (he i)
      rw [abs_mul] at he'
      have hm := mul_le_mul_of_nonneg_right ha (abs_nonneg (c i))
      rw [one_div,← div_eq_inv_mul]
      apply (le_div_iff₀ hd).mpr
      nlinarith
    calc
      _ ≤ ∑ i, (1/d)*|b i| := Finset.sum_le_sum (fun i _ => hb i)
      _ = _ := (Finset.mul_sum ..).symm
  refine ⟨fun i => b i/g i, ⟨?_,?_⟩,?_⟩
  · intro i
    exact mul_div_cancel₀ (b i) (hgn i)
  · apply hbound
    intro i
    exact mul_div_cancel₀ (b i) (hgn i)
  · intro c hc
    funext i
    exact (eq_div_iff (hgn i)).mpr (by simpa only [mul_comm] using hc.1 i)

/-- The full literal original-domain testing system has a common inverse
bound, before the number, positions, actual profiles and bounded offsets
are chosen. All cross-center terms are actual zero integrals. -/
theorem global_physical_testing_uniform_inverse {k₀ k₁ E : ℝ}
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
        (∀ i, (∑ j, c j * globalPhysicalTestingMatrix p κ t ell a χ Ω ξ j i)=b i) ∧
          (∑ i, |c i|) ≤ C*(∑ i, |b i|) := by
  obtain ⟨P,d,hP,hd,hi⟩ := actual_finite_gram_uniform_inverse hk₀ hk hE hχ hχ0 hB
  refine ⟨P,1/d,hP,by positivity,?_⟩
  intro n p κ hp hκ t ell ht hell a Ω ξ hball hdis b
  have hneg (i : Fin n × Fin 2) :
      actualFiniteGramEntry p κ (t i.1) (ell i.1) (a i.1) χ 0 0 ≤ -d :=
    (hi p κ (t i.1) (ell i.1) hp hκ (ht i.1) (hell i.1) (a i.1)).1
  have hh := negative_diagonal_system_unique hd hneg b
  simpa only [global_testing_matrix_action (hP.trans_le hp) (hk₀.trans_le hκ.1)
    t ell a hcut Ω ξ hball hdis] using hh

end RadialPower.LinearInverse
