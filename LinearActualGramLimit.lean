import LinearActualCoefficientLimits
import LinearTranslationGramMatrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory RadialShooting
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse
open ProjectionCell

/-- Actual matching parameters, actual amplitudes, and any actual finite
radial solution yield the genuine manuscript translation Gram limit. -/
theorem actual_finite_gram_tendsto {p κ t ell : ℕ → ℝ} {κ₀ k₀ k₁ E : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hE : 0 ≤ E)
    (hp : Tendsto p atTop atTop) (hκ : Tendsto κ atTop (𝓝 κ₀))
    (hκI : ∀ n, κ n ∈ Icc k₀ k₁) (ht : ∀ n, |t n| ≤ E) (hell : ∀ n, |ell n| ≤ E)
    (hκ₀ : 0 < κ₀)
    (a : ∀ n, PowerSolution (p n) (κ n*p n) (massRatioParameter globalSolution (κ n)+t n/p n))
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ0 : χ 0 = 1) {B : ℝ} (hB : ∀ r, |χ r| ≤ B)
    (i j : Fin 2) :
    Tendsto (fun n => ∫ x : GramPlane,
      (χ (Real.exp (-(p n*concentrationRate (κ n)+ell n))*‖x‖))^2 *
        finiteTranslationGramEntry (a n)
          (amplitudeU (p n) (κ n*p n) (p n*concentrationRate (κ n)+ell n)/κ n)
          (amplitudeV (p n) (κ n*p n) (p n*concentrationRate (κ n)+ell n)) i j x) atTop
      (𝓝 (if i=j then canonicalTranslationGram κ₀ else 0)) := by
  have hq : Tendsto (fun n => κ n*p n) atTop atTop := hκ.pos_mul_atTop hκ₀ hp
  have hs := matching_central_parameter_tendsto hp hκ hκ₀ ht
  have hδ := matching_scale_tendsto hp hκ hκ₀ hell
  have hc := actual_translation_coefficients_tendsto hk₀ hk hE hp hκ hκI hell hκ₀
  have hh := finite_gram_variable_coefficients_tendsto a hp hq hs hδ hc.1 hc.2 hχ hχ0 hB i j
  rw [translationGram_all_entries] at hh
  exact hh

/-- The original-domain physical testing block, with two actual cutoff
factors and actual physical derivatives, has the same genuine diagonal limit. -/
theorem actual_physical_domain_gram_tendsto {p κ t ell : ℕ → ℝ} {κ₀ k₀ k₁ E : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hE : 0 ≤ E)
    (hp : Tendsto p atTop atTop) (hκ : Tendsto κ atTop (𝓝 κ₀))
    (hκI : ∀ n, κ n ∈ Icc k₀ k₁) (ht : ∀ n, |t n| ≤ E) (hell : ∀ n, |ell n| ≤ E)
    (hκ₀ : 0 < κ₀)
    (a : ∀ n, PowerSolution (p n) (κ n*p n) (massRatioParameter globalSolution (κ n)+t n/p n))
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ0 : χ 0 = 1) {B : ℝ} (hB : ∀ r, |χ r| ≤ B)
    (Ω : ℕ → Set GramPlane) (ξ : ℕ → GramPlane) {R : ℝ}
    (hcut : ∀ r, R ≤ r → χ r = 0) (hball : ∀ n, Metric.ball (ξ n) R ⊆ Ω n)
    (i j : Fin 2) :
    Tendsto (fun n => ∫ x in Ω n, physicalTranslationTestingIntegrand (a n) χ
      (p n*concentrationRate (κ n)+ell n) (ξ n) i j x) atTop
      (𝓝 (if i=j then canonicalTranslationGram κ₀ else 0)) := by
  apply (actual_finite_gram_tendsto hk₀ hk hE hp hκ hκI ht hell hκ₀ a hχ hχ0 hB i j).congr'
  filter_upwards [hp.eventually (eventually_gt_atTop 0)] with n hn
  exact (physical_testing_domain_integral_eq (a n) hn (hk₀.trans_le (hκI n).1)
    hcut _ _ (hball n) i j).symm

end RadialPower.LinearInverse
