import FiniteExpansionWeakIntegralBounds
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

namespace RadialPower

variable {α H E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrate a multilinear family after fixing all its directions.
Only these vector-valued sections need to be integrable. -/
def weakIntegralMultilinear (μ : Measure α) (n : ℕ)
    (A : α → H [×n]→L[ℝ] E)
    (hi : ∀ h, Integrable (fun a => A a h) μ)
    (bound : α → ℝ) (hbi : Integrable bound μ)
    (hb : ∀ᵐ a ∂μ, ‖A a‖ ≤ bound a) : H [×n]→L[ℝ] E := by
  let L : MultilinearMap ℝ (fun _ : Fin n => H) E := {
    toFun := fun h => ∫ a, A a h ∂μ
    map_update_add' := by
      intro _ h i x y
      simp only [ContinuousMultilinearMap.map_update_add]
      exact integral_add (hi _) (hi _)
    map_update_smul' := by
      intro _ h i c x
      simp only [ContinuousMultilinearMap.map_update_smul]
      exact integral_smul c _ }
  apply L.mkContinuous (∫ a, bound a ∂μ)
  intro h
  change ‖∫ a, A a h ∂μ‖ ≤ _
  rw [←integral_mul_const]
  apply norm_integral_le_of_norm_le (hbi.mul_const (∏ i, ‖h i‖))
  filter_upwards [hb] with a ha
  exact (A a).le_opNorm h |>.trans (mul_le_mul_of_nonneg_right ha (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))

theorem weakIntegralMultilinear_apply (μ : Measure α) (n : ℕ)
    (A : α → H [×n]→L[ℝ] E)
    (hi : ∀ h, Integrable (fun a => A a h) μ)
    (bound : α → ℝ) (hbi : Integrable bound μ)
    (hb : ∀ᵐ a ∂μ, ‖A a‖ ≤ bound a) (h : Fin n → H) :
    weakIntegralMultilinear μ n A hi bound hbi hb h=∫ a, A a h ∂μ := rfl

theorem norm_weakMultilinear_sub_le (μ : Measure α) (n : ℕ)
    (L M : H [×n]→L[ℝ] E) {A B : α → H [×n]→L[ℝ] E}
    (hL : ∀ h, L h=∫ a, A a h ∂μ) (hM : ∀ h, M h=∫ a, B a h ∂μ)
    (hA : ∀ h, Integrable (fun a => A a h) μ)
    (hB : ∀ h, Integrable (fun a => B a h) μ)
    {bound : α → ℝ} (hi : Integrable bound μ)
    (hb : ∀ᵐ a ∂μ, ‖A a-B a‖ ≤ bound a) :
    ‖L-M‖ ≤ ∫ a, bound a ∂μ := by
  have hC : 0 ≤ ∫ a, bound a ∂μ := integral_nonneg_of_ae
    (hb.mono (fun a ha => (norm_nonneg (A a-B a)).trans ha))
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro h
  change ‖L h-M h‖ ≤ _
  rw [hL,hM,←integral_sub (hA h) (hB h),←integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.mul_const (∏ i, ‖h i‖))
  filter_upwards [hb] with a ha
  exact ((A a-B a).le_opNorm h).trans (mul_le_mul_of_nonneg_right ha
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))

end RadialPower

#print axioms RadialPower.weakIntegralMultilinear
#print axioms RadialPower.norm_weakMultilinear_sub_le
