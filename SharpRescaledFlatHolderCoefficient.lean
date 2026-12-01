import SharpRescaledHolderCoefficient
import SharpFlatNewtonJetMap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section
open Set Metric
open scoped NNReal ENNReal

namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis.Schauder

/-- The genuinely rescaled graph coefficients lie in the fixed unit-disk
data space, with a common bound before the scale is chosen. -/
theorem rescaled_graph_flat_holder_bound {α : ℝ≥0} (hα1 : α ≤ 1)
    {η : ℂ → ℝ} (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ closedBall (0 : ℂ) 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχ0 : deriv χ 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ a b : FlatHolderData α 1,
        (∀ z : ℂ, a.1 z = η z * deriv χ (t * z.re)) ∧
        (∀ z : ℂ, b.1 z = η z * (deriv χ (t * z.re)) ^ 2) ∧
        ‖a‖ + ‖b‖ ≤ C * t := by
  obtain ⟨C, hC, hbound⟩ := rescaled_graph_slope_holder_small hα1 hη hc hχ hχ0
  refine ⟨C, hC, ?_⟩
  intro t ht ht1
  obtain ⟨a, b, ha, hb, hab⟩ := hbound t ht ht1
  let a' : FlatHolderData α 1 := ⟨a.1, fun z hz => a.2 z (fun hz' => hz (hs hz'))⟩
  let b' : FlatHolderData α 1 := ⟨b.1, fun z hz => b.2 z (fun hz' => hz (hs hz'))⟩
  exact ⟨a', b', ha, hb, hab⟩

/-- Any prescribed small Holder norm is attained by choosing a single
positive scale threshold. The coefficient formulas remain literal. -/
theorem rescaled_graph_flat_holder_small {α : ℝ≥0} (hα1 : α ≤ 1)
    {η : ℂ → ℝ} (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ closedBall (0 : ℂ) 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχ0 : deriv χ 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∃ a b : FlatHolderData α 1,
        (∀ z : ℂ, a.1 z = η z * deriv χ (t * z.re)) ∧
        (∀ z : ℂ, b.1 z = η z * (deriv χ (t * z.re)) ^ 2) ∧
        ‖a‖ + ‖b‖ ≤ ε := by
  obtain ⟨C, hC, hbound⟩ := rescaled_graph_flat_holder_bound hα1 hη hc hs hχ hχ0
  refine ⟨min 1 (ε / C), lt_min (by norm_num) (div_pos hε hC), min_le_left _ _, ?_⟩
  intro t ht ht₀
  obtain ⟨a, b, ha, hb, hab⟩ := hbound t ht (ht₀.trans (min_le_left _ _))
  refine ⟨a, b, ha, hb, hab.trans ?_⟩
  calc
    C * t ≤ C * (ε / C) :=
      mul_le_mul_of_nonneg_left (ht₀.trans (min_le_right _ _)) hC.le
    _ = ε := by field_simp

/-- A support assumption before closure also suffices, since the target
unit disk is closed. -/
theorem rescaled_graph_flat_holder_small_of_support {α : ℝ≥0} (hα1 : α ≤ 1)
    {η : ℂ → ℝ} (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hs : Function.support η ⊆ closedBall (0 : ℂ) 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχ0 : deriv χ 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∃ a b : FlatHolderData α 1,
        (∀ z : ℂ, a.1 z = η z * deriv χ (t * z.re)) ∧
        (∀ z : ℂ, b.1 z = η z * (deriv χ (t * z.re)) ^ 2) ∧
        ‖a‖ + ‖b‖ ≤ ε :=
  rescaled_graph_flat_holder_small hα1 hη hc
    (closure_minimal hs isClosed_closedBall) hχ hχ0 hε

end RadialPower.SharpSchauder
