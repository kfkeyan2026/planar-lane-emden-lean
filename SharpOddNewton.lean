import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.LogarithmicPotential.CutoffPoisson
import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.Reflection

noncomputable section

open DifferentialGeometry.Analysis MeasureTheory

namespace RadialPower.SharpSchauder

theorem logarithmicPotential_conj_of_odd (f : ℂ → ℝ)
    (hf : ∀ z, f (Complex.conjLIE z) = -f z) (z : ℂ) :
    logarithmicPotential f (Complex.conjLIE z) =
      -logarithmicPotential f z := by
  have hnorm (w : ℂ) :
      ‖Complex.conjLIE z - Complex.conjLIE w‖ = ‖z - w‖ := by
    simpa only [map_sub] using Complex.conjLIE.norm_map (z - w)
  have hchange :=
    Complex.conjLIE.measurePreserving.integral_comp
      Complex.conjLIE.toHomeomorph.measurableEmbedding
      (fun w : ℂ => f w * Real.log ‖Complex.conjLIE z - w‖)
  have hint :
      (∫ w : ℂ, f w * Real.log ‖Complex.conjLIE z - w‖) =
        -(∫ w : ℂ, f w * Real.log ‖z - w‖) := by
    calc
      (∫ w : ℂ, f w * Real.log ‖Complex.conjLIE z - w‖) =
          ∫ w : ℂ,
            f (Complex.conjLIE w) *
              Real.log ‖Complex.conjLIE z - Complex.conjLIE w‖ :=
        hchange.symm
      _ = ∫ w : ℂ, -(f w * Real.log ‖z - w‖) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun w => by
          dsimp only
          rw [hf w, hnorm w, neg_mul]
      _ = -(∫ w : ℂ, f w * Real.log ‖z - w‖) := integral_neg _
  unfold logarithmicPotential
  rw [hint]
  ring

theorem logarithmicPotential_oddReflection_conj (f : ℂ → ℝ) (z : ℂ) :
    logarithmicPotential (oddReflection f) (Complex.conjLIE z) =
      -logarithmicPotential (oddReflection f) z := by
  exact logarithmicPotential_conj_of_odd
    (oddReflection f) (oddReflection_conj f) z

theorem logarithmicPotential_oddReflection_axis (f : ℂ → ℝ) (x : ℝ) :
    logarithmicPotential (oddReflection f) (x : ℂ) = 0 := by
  have hc : Complex.conjLIE (x : ℂ) = (x : ℂ) := by
    change (starRingEnd ℂ) (x : ℂ) = (x : ℂ)
    simp
  have h := logarithmicPotential_oddReflection_conj f (x : ℂ)
  rw [hc] at h
  linarith

end RadialPower.SharpSchauder
