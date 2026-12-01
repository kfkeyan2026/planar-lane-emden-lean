import ReducedTranslationKernelDerivative
import ReducedRadialCutoffDerivative
import ReducedMultiplierIntegrationByParts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open ProjectedLinear RadialShooting
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem normalizedTranslationKernel_eq (l : Fin 2) (y : E) :
    normalizedTranslationKernel l y=Real.exp (equalProfile ‖y‖)*(y l/(8+‖y‖^2)) := by
  rw [normalizedTranslationKernel,equalProfile_exp]
  field_simp

theorem normalizedTranslationKernel_bound (l : Fin 2) (y : E) :
    |normalizedTranslationKernel l y| ≤ Real.exp (equalProfile ‖y‖) := by
  rw [normalizedTranslationKernel_eq,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (translation_coordinate_bound y l) (Real.exp_pos _).le).trans_eq (mul_one _)

theorem coordinatePartial_le_fderiv_norm (f : E → ℝ) (x : E) (i : Fin 2) :
    |coordinatePartial f i x| ≤ ‖fderiv ℝ f x‖ := by
  have hh := (fderiv ℝ f x).le_opNorm (EuclideanSpace.single i 1)
  simpa only [coordinatePartial,Real.norm_eq_abs,PiLp.norm_single,norm_one,mul_one] using hh

theorem translationTestingWeight_eq_kernel (χ : ℝ → ℝ) (δ : ℝ) (ξ x : E) (l : Fin 2) :
    translationTestingWeight χ δ ξ l x=
      χ ‖x-ξ‖*δ⁻¹^2*normalizedTranslationKernel l (δ⁻¹ • (x-ξ)) := by
  rw [normalizedTranslationKernel_eq]
  unfold translationTestingWeight
  ring

theorem translationTestingWeight_coordinatePartial {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0:ℝ),χ s=1)
    (δ : ℝ) (ξ x : E) (l i : Fin 2) :
    coordinatePartial (translationTestingWeight χ δ ξ l) i x=
      δ⁻¹^2*(coordinatePartial (fun y => χ ‖y-ξ‖) i x*
        normalizedTranslationKernel l (δ⁻¹ • (x-ξ))+
        χ ‖x-ξ‖*δ⁻¹*coordinatePartial (normalizedTranslationKernel l) i (δ⁻¹ • (x-ξ))) := by
  have hy : HasFDerivAt (fun y:E => δ⁻¹ • (y-ξ))
      (δ⁻¹ • ContinuousLinearMap.id ℝ E) x :=
    ((hasFDerivAt_id x).sub_const ξ).const_smul δ⁻¹
  have hc := ((radial_cutoff_contDiff hχ hnear ξ).differentiable (by norm_num) x).hasFDerivAt
  have hk := (normalizedTranslationKernel_contDiff l).differentiable (by simp) (δ⁻¹ • (x-ξ))
  have hd := (hc.mul_const (δ⁻¹^2)).mul (hk.hasFDerivAt.comp x hy)
  have he : translationTestingWeight χ δ ξ l=(fun y => χ ‖y-ξ‖*δ⁻¹^2*
      normalizedTranslationKernel l (δ⁻¹ • (y-ξ))) := by
    funext y
    exact translationTestingWeight_eq_kernel χ δ ξ y l
  rw [he]
  unfold coordinatePartial
  erw [hd.fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_eq_mul,Function.comp_apply]
  ring

theorem translationTestingWeight_derivative_bubble_bound {χ : ℝ → ℝ} {B K δ : ℝ}
    (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0:ℝ),χ s=1)
    (hB : ∀ s,|χ s| ≤ B) (hK : ∀ ξ x:E,‖fderiv ℝ (fun y => χ ‖y-ξ‖) x‖ ≤ K)
    (hδ : 0 < δ) (ξ x : E) (l i : Fin 2) :
    |coordinatePartial (translationTestingWeight χ δ ξ l) i x| ≤
      (K+B*δ⁻¹)*(δ⁻¹^2*Real.exp (equalProfile ‖δ⁻¹ • (x-ξ)‖)) := by
  let y := δ⁻¹ • (x-ξ)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK ξ x)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hD := (coordinatePartial_le_fderiv_norm (fun y => χ ‖y-ξ‖) x i).trans (hK ξ x)
  have hT := (coordinatePartial_le_fderiv_norm (normalizedTranslationKernel l) y i).trans
    (normalizedTranslationKernel_derivative_bound l y)
  rw [translationTestingWeight_coordinatePartial hχ hnear,abs_mul,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ δ⁻¹^2*(|coordinatePartial (fun y => χ ‖y-ξ‖) i x*normalizedTranslationKernel l y|+
        |χ ‖x-ξ‖*δ⁻¹*coordinatePartial (normalizedTranslationKernel l) i y|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)
    _ = δ⁻¹^2*(|coordinatePartial (fun y => χ ‖y-ξ‖) i x| * |normalizedTranslationKernel l y|+
        |χ ‖x-ξ‖| * δ⁻¹ * |coordinatePartial (normalizedTranslationKernel l) i y|) := by
      simp only [abs_mul,abs_of_pos (inv_pos.mpr hδ)]
    _ ≤ δ⁻¹^2*(K*Real.exp (equalProfile ‖y‖)+B*δ⁻¹*Real.exp (equalProfile ‖y‖)) := by
      gcongr
      · exact normalizedTranslationKernel_bound l y
      · exact hB _
    _ = _ := by dsimp only [y]; ring

end RadialPower.ReducedEquations
