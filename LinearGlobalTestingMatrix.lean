import LinearPhysicalGramInverse
import LinearDisjointTesting
import LinearTestingWeightBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set MeasureTheory RadialShooting
open scoped BigOperators
noncomputable section
namespace RadialPower.LinearInverse
open ProjectionCell ProjectedLinear

def physicalTranslationTest {p κ s : ℝ} (a : PowerSolution p (κ*p) s)
    (χ : ℝ → ℝ) (L : ℝ) (ξ : GramPlane) (j : Fin 2) (x : GramPlane) : ℝ :=
  let δ := Real.exp (-L)
  χ ‖x-ξ‖ * (p*δ*fderiv ℝ
    (physicalRadialComponent (amplitudeU p (κ*p) L) (κ*p) δ ξ a.u) x
      (EuclideanSpace.basisFun (Fin 2) ℝ j) + p*δ*fderiv ℝ
    (physicalRadialComponent (amplitudeV p (κ*p) L) p δ ξ a.v) x
      (EuclideanSpace.basisFun (Fin 2) ℝ j))

def globalPhysicalTestingMatrix {n : ℕ} (p κ : ℝ) (t ell : Fin n → ℝ)
    (a : ∀ i, PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t i/p))
    (χ : ℝ → ℝ) (Ω : Set GramPlane) (ξ : Fin n → GramPlane) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ := fun i j =>
  ∫ x in Ω, translationTestingWeight χ (Real.exp (-(p*concentrationRate κ+ell i.1)))
    (ξ i.1) i.2 x * physicalTranslationTest (a j.1) χ
      (p*concentrationRate κ+ell j.1) (ξ j.1) j.2 x

theorem global_physical_testing_integrable {n : ℕ} {p κ : ℝ}
    (hp : 0 < p) (hκ : 0 < κ) (t ell : Fin n → ℝ)
    (a : ∀ i, PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t i/p))
    {χ : ℝ → ℝ} (hχ : Continuous χ) {B R : ℝ} (hB : ∀ r, |χ r| ≤ B)
    (hcut : ∀ r, R ≤ r → χ r = 0) (Ω : Set GramPlane) (ξ : Fin n → GramPlane)
    (hdis : Pairwise (fun i j => Disjoint (Metric.ball (ξ i) R) (Metric.ball (ξ j) R)))
    (i j : Fin n × Fin 2) :
    IntegrableOn (fun x => translationTestingWeight χ
      (Real.exp (-(p*concentrationRate κ+ell i.1))) (ξ i.1) i.2 x *
      physicalTranslationTest (a j.1) χ (p*concentrationRate κ+ell j.1)
        (ξ j.1) j.2 x) Ω := by
  rcases i with ⟨i,l⟩; rcases j with ⟨j,m⟩
  by_cases hij : i=j
  · subst j
    exact physical_testing_domain_integrable (a i) hp hκ Ω hχ hB _ _ l m
  · have hz (x : GramPlane) : translationTestingWeight χ
        (Real.exp (-(p*concentrationRate κ+ell i))) (ξ i) l x *
        physicalTranslationTest (a j) χ (p*concentrationRate κ+ell j) (ξ j) m x = 0 := by
      rcases mul_eq_zero.mp (disjoint_cutoff_product_zero hcut (hdis hij) x) with hi | hj
      · simp [translationTestingWeight,hi]
      · simp [physicalTranslationTest,hj]
    simp only [hz]
    exact integrable_zero _ _ _

theorem global_physical_testing_matrix_eq {n : ℕ} {p κ : ℝ}
    (hp : 0 < p) (hκ : 0 < κ) (t ell : Fin n → ℝ)
    (a : ∀ i, PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t i/p))
    {χ : ℝ → ℝ} {R : ℝ} (hcut : ∀ r, R ≤ r → χ r = 0)
    (Ω : Set GramPlane) (ξ : Fin n → GramPlane)
    (hball : ∀ i, Metric.ball (ξ i) R ⊆ Ω)
    (hdis : Pairwise (fun i j => Disjoint (Metric.ball (ξ i) R) (Metric.ball (ξ j) R)))
    (i j : Fin n × Fin 2) :
    globalPhysicalTestingMatrix p κ t ell a χ Ω ξ i j =
      if i=j then actualFiniteGramEntry p κ (t i.1) (ell i.1) (a i.1) χ 0 0 else 0 := by
  rcases i with ⟨i,l⟩; rcases j with ⟨j,m⟩
  by_cases hij : i=j
  · subst j
    have hsame : globalPhysicalTestingMatrix p κ t ell a χ Ω ξ (i,l) (i,m) =
        physicalDomainGramMatrix p κ (t i) (ell i) (a i) χ Ω (ξ i) l m := rfl
    rw [hsame,physicalDomainGramMatrix_eq (a i) hp hκ hcut Ω (ξ i) (hball i),
      actualFiniteGramMatrix_eq]
    simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,
      Prod.mk.injEq,true_and]
  · have hzero : globalPhysicalTestingMatrix p κ t ell a χ Ω ξ (i,l) (j,m) = 0 :=
      disjoint_physical_weight_test_integral hcut (hdis hij) _ l _ Ω
    rw [hzero,if_neg (by simp [hij])]

end RadialPower.LinearInverse
