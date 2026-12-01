import ReducedTestingWeightDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open ProjectedLinear RadialShooting
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem translationTestingWeight_derivative_integrable_bound {χ : ℝ → ℝ} {B K δ : ℝ}
    (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0:ℝ),χ s=1)
    (hB : ∀ s,|χ s| ≤ B) (hK : ∀ ξ x:E,‖fderiv ℝ (fun y => χ ‖y-ξ‖) x‖ ≤ K)
    (hδ : 0 < δ) (ξ : E) (l i : Fin 2) :
    Integrable (coordinatePartial (translationTestingWeight χ δ ξ l) i) ∧
      (∫ x:E,|coordinatePartial (translationTestingWeight χ δ ξ l) i x|) ≤
        (K+B*δ⁻¹)*(∫ y:E,Real.exp (equalProfile ‖y‖)) := by
  have hi := (scaled_equal_bubble_integrable hδ ξ).const_mul (K+B*δ⁻¹)
  have hc : Continuous (coordinatePartial (translationTestingWeight χ δ ξ l) i) :=
    ((translationTestingWeight_contDiff hχ hnear δ ξ l).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hbd := ae_of_all volume (fun x => translationTestingWeight_derivative_bubble_bound
    hχ hnear hB hK hδ ξ x l i)
  have hI : Integrable (coordinatePartial (translationTestingWeight χ δ ξ l) i) :=
    hi.mono' hc.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hbd)
  refine ⟨hI,?_⟩
  have hh := integral_mono_ae hI.abs hi hbd
  simpa only [integral_const_mul,scaled_equal_bubble_integral hδ ξ] using hh

/-- The literal testing weights have an actual derivative L1 bound C/delta.
The one constant precedes the scale, center, both coordinate indices and
the integration region. Cutoff derivative bounds are derived internally. -/
theorem translationTestingWeight_derivative_L1_uniform {χ : ℝ → ℝ} {ρ : ℝ}
    (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0:ℝ),χ s=1)
    (hB : ∀ s,|χ s| ≤ 1) (hcut : ∀ s,2*ρ ≤ s → χ s=0) :
    ∃ C : ℝ,0 < C ∧ ∀ δ:ℝ,0 < δ → δ ≤ 1 → ∀ ξ:E,∀ l i:Fin 2,
      Integrable (coordinatePartial (translationTestingWeight χ δ ξ l) i) ∧
        ∀ A:Set E,(∫ x in A,|coordinatePartial (translationTestingWeight χ δ ξ l) i x|) ≤ C/δ := by
  obtain ⟨K,hK0,hK⟩ := radial_cutoff_derivative_uniform hχ hnear hcut
  let I : ℝ := ∫ y:E,Real.exp (equalProfile ‖y‖)
  have hI : 0 ≤ I := integral_nonneg (fun _ => (Real.exp_pos _).le)
  let C : ℝ := (K+1)*I+1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro δ hδ hδ1 ξ l i
  obtain ⟨hi,hb⟩ := translationTestingWeight_derivative_integrable_bound hχ hnear hB hK hδ ξ l i
  refine ⟨hi,?_⟩
  intro A
  have hd : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
  have hkd : K+1*δ⁻¹ ≤ (K+1)*δ⁻¹ := by nlinarith
  calc
    _ ≤ ∫ x:E,|coordinatePartial (translationTestingWeight χ δ ξ l) i x| :=
      setIntegral_le_integral hi.abs (ae_of_all _ (fun _ => abs_nonneg _))
    _ ≤ (K+1*δ⁻¹)*I := hb
    _ ≤ ((K+1)*δ⁻¹)*I := mul_le_mul_of_nonneg_right hkd hI
    _ ≤ C/δ := by
      dsimp only [C]
      rw [div_eq_mul_inv]
      nlinarith [inv_pos.mpr hδ]

end RadialPower.ReducedEquations
