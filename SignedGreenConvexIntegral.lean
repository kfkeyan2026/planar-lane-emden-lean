import SignedGreenWithinIntegral
import SignedGreenCompactKernelFamily

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.SignedGreen

/-- On an actual compact convex parameter set, jointly continuous kernels
and their genuine within derivatives can be integrated against L1 data.
Compactness and the mean value theorem supply the domination internally. -/
theorem compact_convex_kernel_hasFDerivWithinAt
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {S : Set E} (hSc : IsCompact S) (hS : Convex ℝ S)
    (μ : Measure X) {g : X → ℝ} (hg : Integrable g μ)
    (F : E → X → ℝ) (D : E → X → E →L[ℝ] ℝ)
    (hF : Continuous (fun z : S × X => F z.1 z.2))
    (hD : Continuous (fun z : S × X => D z.1 z.2))
    (hd : ∀ x ∈ S, ∀ a, HasFDerivWithinAt (fun y => F y a) (D x a) S x)
    {x₀ : E} (hx₀ : x₀ ∈ S) :
    HasFDerivWithinAt (fun x => ∫ a, F x a*g a ∂μ)
      (∫ a, g a • D x₀ a ∂μ) S x₀ := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hSc
  let Φ : C(S × X,ℝ) := ⟨_,hF⟩
  let Ψ : C(S × X,E →L[ℝ] ℝ) := ⟨_,hD⟩
  have hi (x : E) (hx : x ∈ S) : Integrable (fun a => F x a*g a) μ := by
    exact hg.bdd_mul (hF.comp ((continuous_const : Continuous (fun _ : X => (⟨x,hx⟩ : S))).prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun a => ContinuousMap.norm_coe_le_norm Φ (⟨x,hx⟩,a))
  have hiD : Integrable (fun a => g a • D x₀ a) μ := by
    exact hg.smul_bdd ‖Ψ‖ (hD.comp ((continuous_const : Continuous (fun _ : X => (⟨x₀,hx₀⟩ : S))).prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun a => ContinuousMap.norm_coe_le_norm Ψ (⟨x₀,hx₀⟩,a))
  apply hasFDerivWithinAt_integral_of_integrable_lipschitz μ hx₀
    (fun x a => F x a*g a) (fun a => g a • D x₀ a) hi hiD
    (fun a => ‖Ψ‖*|g a|) (hg.norm.const_mul ‖Ψ‖)
  · exact Eventually.of_forall fun a x hx => by
      have hh := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun y hy => hd y hy a)
        (fun y hy => ContinuousMap.norm_coe_le_norm Ψ (⟨y,hy⟩,a)) hx₀ hx
      calc
        ‖F x a*g a-F x₀ a*g a‖ = ‖F x a-F x₀ a‖*|g a| := by rw [← sub_mul,norm_mul,Real.norm_eq_abs (g a)]
        _ ≤ (‖Ψ‖*‖x-x₀‖)*|g a| := mul_le_mul_of_nonneg_right hh (abs_nonneg _)
        _ = _ := by ring
  · exact Eventually.of_forall fun a => by
      convert (hd x₀ hx₀ a).const_smul (g a) using 1 <;>
        first | rfl | (ext y; exact mul_comm _ _)

end RadialPower.SignedGreen
