import ReducedWeightedKernelDerivative
import ReducedTestingWeightDerivativeL1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open ProjectedLinear RadialShooting
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem translationTestingWeight_weighted_derivative_bound {χ : ℝ → ℝ} {B K δ : ℝ}
    (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0:ℝ),χ s=1)
    (hB : ∀ s,|χ s| ≤ B) (hK : ∀ ξ x:E,‖fderiv ℝ (fun y => χ ‖y-ξ‖) x‖ ≤ K)
    (hδ : 0 < δ) (ξ x : E) (l i : Fin 2) :
    ‖x-ξ‖ * |coordinatePartial (translationTestingWeight χ δ ξ l) i x| ≤
      (K*δ+7*B)*(δ⁻¹^2*Real.exp (equalProfile ‖δ⁻¹ • (x-ξ)‖)) := by
  let y := δ⁻¹ • (x-ξ)
  have hn : ‖x-ξ‖=δ*‖y‖ := by
    dsimp only [y]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ)]
    field_simp
  have hD := (coordinatePartial_le_fderiv_norm (fun y => χ ‖y-ξ‖) x i).trans (hK ξ x)
  have hT : ‖y‖ * |coordinatePartial (normalizedTranslationKernel l) i y| ≤
      7*Real.exp (equalProfile ‖y‖) :=
    (mul_le_mul_of_nonneg_left (coordinatePartial_le_fderiv_norm _ y i) (norm_nonneg y)).trans
      (normalizedTranslationKernel_weighted_derivative_bound l y)
  have hV := normalizedTranslationKernel_weighted_bound l y
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK ξ x)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [translationTestingWeight_coordinatePartial hχ hnear,abs_mul,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ ‖x-ξ‖*(δ⁻¹^2*(|coordinatePartial (fun y => χ ‖y-ξ‖) i x*normalizedTranslationKernel l y|+
        |χ ‖x-ξ‖*δ⁻¹*coordinatePartial (normalizedTranslationKernel l) i y|)) := by
      gcongr
      exact abs_add_le _ _
    _ = δ⁻¹^2*(δ*|coordinatePartial (fun y => χ ‖y-ξ‖) i x| * (‖y‖ * |normalizedTranslationKernel l y|)+
        |χ ‖x-ξ‖| * (δ*δ⁻¹)*(‖y‖ * |coordinatePartial (normalizedTranslationKernel l) i y|)) := by
      rw [hn]
      simp only [abs_mul,abs_of_pos (inv_pos.mpr hδ)]
      ring
    _ = δ⁻¹^2*(δ*|coordinatePartial (fun y => χ ‖y-ξ‖) i x| * (‖y‖ * |normalizedTranslationKernel l y|)+
        |χ ‖x-ξ‖| * (‖y‖ * |coordinatePartial (normalizedTranslationKernel l) i y|)) := by
      rw [mul_inv_cancel₀ hδ.ne',mul_one]
    _ ≤ δ⁻¹^2*(δ*K*Real.exp (equalProfile ‖y‖)+B*(7*Real.exp (equalProfile ‖y‖))) := by
      gcongr
      exact hB _
    _ = _ := by dsimp only [y]; ring

/-- The actual derivative first moment is uniformly bounded independently
of the concentration scale, center, coordinate pair, and integration set. -/
theorem translationTestingWeight_derivative_firstMoment_uniform {χ : ℝ → ℝ} {ρ : ℝ}
    (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0:ℝ),χ s=1)
    (hB : ∀ s,|χ s| ≤ 1) (hcut : ∀ s,2*ρ ≤ s → χ s=0) :
    ∃ C : ℝ,0 < C ∧ ∀ δ:ℝ,0 < δ → δ ≤ 1 → ∀ ξ:E,∀ l i:Fin 2,
      Integrable (fun x => ‖x-ξ‖ * |coordinatePartial (translationTestingWeight χ δ ξ l) i x|) ∧
      ∀ A:Set E,(∫ x in A,‖x-ξ‖ * |coordinatePartial (translationTestingWeight χ δ ξ l) i x|) ≤ C := by
  obtain ⟨K,hK0,hK⟩ := radial_cutoff_derivative_uniform hχ hnear hcut
  let I : ℝ := ∫ y:E,Real.exp (equalProfile ‖y‖)
  have hI : 0 ≤ I := integral_nonneg (fun _ => (Real.exp_pos _).le)
  refine ⟨(K+7)*I+1,by positivity,?_⟩
  intro δ hδ hδ1 ξ l i
  have hi := (scaled_equal_bubble_integrable hδ ξ).const_mul (K*δ+7*1)
  have hc : Continuous (fun x => ‖x-ξ‖ * |coordinatePartial (translationTestingWeight χ δ ξ l) i x|) :=
    ((continuous_id.sub continuous_const).norm).mul
      ((((translationTestingWeight_contDiff hχ hnear δ ξ l).continuous_fderiv (by norm_num)).clm_apply continuous_const).abs)
  have hbd := ae_of_all volume (fun x => translationTestingWeight_weighted_derivative_bound hχ hnear hB hK hδ ξ x l i)
  have hnon (x:E) : 0 ≤ ‖x-ξ‖ * |coordinatePartial (translationTestingWeight χ δ ξ l) i x| := by positivity
  have hmem : Integrable (fun x => ‖x-ξ‖ * |coordinatePartial (translationTestingWeight χ δ ξ l) i x|) :=
    hi.mono' hc.aestronglyMeasurable (by simpa only [Real.norm_eq_abs,abs_of_nonneg (hnon _)] using hbd)
  refine ⟨hmem,?_⟩
  intro A
  calc
    _ ≤ ∫ x:E,‖x-ξ‖ * |coordinatePartial (translationTestingWeight χ δ ξ l) i x| :=
      setIntegral_le_integral hmem (ae_of_all _ hnon)
    _ ≤ (K*δ+7*1)*I := by
      have hh := integral_mono_ae hmem hi hbd
      simpa only [integral_const_mul,scaled_equal_bubble_integral hδ ξ] using hh
    _ ≤ (K+7)*I+1 := by nlinarith [mul_le_mul_of_nonneg_left hδ1 hK0.le]

end RadialPower.ReducedEquations
