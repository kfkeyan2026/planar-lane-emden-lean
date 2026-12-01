import LinearPhysicalDiskChart
import LinearTestingWeightIntegrals

open Set MeasureTheory

noncomputable section

namespace RadialPower.ProjectedLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

set_option autoImplicit false

theorem integral_complex_ball_odd (f : ℂ → ℝ) (R : ℝ)
    (ho : ∀ z, f (-z) = -f z) :
    (∫ z in Metric.closedBall (0 : ℂ) R, f z) = 0 := by
  let N : ℂ ≃ₗᵢ[ℝ] ℂ := LinearIsometryEquiv.neg ℝ
  have hp :
      N ⁻¹' Metric.closedBall (0 : ℂ) R =
        Metric.closedBall (0 : ℂ) R := by
    ext z
    simp [N, Metric.mem_closedBall, dist_eq_norm]
  have hh := N.measurePreserving.setIntegral_preimage_emb
    N.toHomeomorph.measurableEmbedding f (Metric.closedBall (0 : ℂ) R)
  rw [hp] at hh
  have hn : (fun z : ℂ => f (N z)) = fun z => -f z := by
    funext z
    exact ho z
  rw [hn, integral_neg] at hh
  linarith

theorem physical_radial_translation_weight_zero {χ : ℝ → ℝ}
    (hχ : Continuous χ) (δ : ℝ) (ξ : Plane) (j : Fin 2) (R : ℝ)
    {S : Plane → ℝ}
    (hS : ContinuousOn S (Metric.closedBall ξ R))
    (hrad : ∀ x y : Plane, ‖x - ξ‖ = ‖y - ξ‖ → S x = S y) :
    IntegrableOn
        (fun x => translationTestingWeight χ δ ξ j x * S x)
        (Metric.closedBall ξ R) ∧
      (∫ x in Metric.closedBall ξ R,
        translationTestingWeight χ δ ξ j x * S x) = 0 := by
  have hc : ContinuousOn
      (fun x => translationTestingWeight χ δ ξ j x * S x)
      (Metric.closedBall ξ R) :=
    (translationTestingWeight_continuous hχ δ ξ j).continuousOn.mul hS
  have hi : IntegrableOn
      (fun x => translationTestingWeight χ δ ξ j x * S x)
      (Metric.closedBall ξ R) := by
    exact hc.integrableOn_compact (isCompact_closedBall ξ R)
  refine ⟨hi, ?_⟩
  rw [integral_physicalComplexChart
    (fun x => translationTestingWeight χ δ ξ j x * S x) ξ R]
  apply integral_complex_ball_odd
  intro z
  have hs : S (physicalComplexChart ξ (-z)) =
      S (physicalComplexChart ξ z) := by
    apply hrad
    simp [physicalComplexChart]
  have hq : translationTestingWeight χ δ ξ j (physicalComplexChart ξ (-z)) =
      -translationTestingWeight χ δ ξ j (physicalComplexChart ξ z) := by
    simp [translationTestingWeight, physicalComplexChart, smul_neg,
      PiLp.neg_apply]
    ring
  rw [hq, hs, neg_mul]

end RadialPower.ProjectedLinear
