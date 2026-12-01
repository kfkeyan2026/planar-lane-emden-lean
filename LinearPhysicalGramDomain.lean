import LinearPhysicalGramRescaling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial RadialShooting Metric
noncomputable section
namespace RadialPower.LinearInverse

/-- The physical testing integrand vanishes outside the actual cutoff ball. -/
theorem physical_testing_zero_outside {p κ s : ℝ} (a : PowerSolution p (κ*p) s)
    {χ : ℝ → ℝ} {R : ℝ} (hχ : ∀ r, R ≤ r → χ r = 0)
    (L : ℝ) (ξ : GramPlane) (i j : Fin 2) {x : GramPlane}
    (hx : x ∉ ball ξ R) : physicalTranslationTestingIntegrand a χ L ξ i j x = 0 := by
  have hr : R ≤ ‖x-ξ‖ := le_of_not_gt (by simpa only [mem_ball,dist_eq_norm] using hx)
  simp only [physicalTranslationTestingIntegrand,hχ _ hr,zero_mul,mul_zero]

/-- No whole-plane replacement is assumed: the original-domain integral
is the same literal inner-coordinate cutoff-squared integral by support. -/
theorem physical_testing_domain_integral_eq {p κ s : ℝ} (a : PowerSolution p (κ*p) s)
    (hp : 0 < p) (hκ : 0 < κ) {Ω : Set GramPlane} {χ : ℝ → ℝ} {R : ℝ}
    (hχ : ∀ r, R ≤ r → χ r = 0) (L : ℝ) (ξ : GramPlane)
    (hball : ball ξ R ⊆ Ω) (i j : Fin 2) :
    (∫ x in Ω, physicalTranslationTestingIntegrand a χ L ξ i j x) =
      ∫ y : GramPlane, (χ (Real.exp (-L)*‖y‖))^2 * finiteTranslationGramEntry a
        (ProjectionCell.amplitudeU p (κ*p) L/κ) (ProjectionCell.amplitudeV p (κ*p) L) i j y := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact physical_testing_integral_eq a hp hκ χ L ξ i j
  · intro x hx
    exact physical_testing_zero_outside a hχ L ξ i j (fun hb => hx (hball hb))

theorem physical_testing_domain_integrable {p κ s : ℝ} (a : PowerSolution p (κ*p) s)
    (hp : 0 < p) (hκ : 0 < κ) (Ω : Set GramPlane) {χ : ℝ → ℝ} (hχ : Continuous χ)
    {B : ℝ} (hB : ∀ r, |χ r| ≤ B) (L : ℝ) (ξ : GramPlane) (i j : Fin 2) :
    IntegrableOn (physicalTranslationTestingIntegrand a χ L ξ i j) Ω :=
  (physical_testing_integrable a hp hκ hχ hB L ξ i j).integrableOn

end RadialPower.LinearInverse
