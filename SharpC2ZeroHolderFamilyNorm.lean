import SharpC2ZeroHolderOperations

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set
open scoped NNReal ContDiff

namespace RadialPower.SharpSchauder

open DifferentialGeometry.Analysis.Schauder ProjectionBoundaryRegularity

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem c2ZeroHolderFamilyCLM_norm_le
    {α : ℝ≥0}
    {Ω : Set E}
    (hUD : UniqueDiffOn ℝ (closure Ω))
    {X : Type*}
    [NormedAddCommGroup X]
    [NormedSpace ℝ X]
    (u : X → E → ℝ)
    (hadd : ∀ a b : X, EqOn (u (a + b)) (u a + u b) (closure Ω))
    (hsmul : ∀ (t : ℝ) (a : X), EqOn (u (t • a)) (t • u a) (closure Ω))
    {C : ℝ}
    (hC : 0 ≤ C)
    (hB : ∀ a : X, ActualC2HolderBound (α : ℝ) (closure Ω) (u a) (C * ‖a‖))
    (hz : ∀ a : X, EqOn (u a) (fun _ => 0) (frontier Ω)) :
    ‖c2ZeroHolderFamilyCLM hUD u hadd hsmul hC hB hz‖ ≤ 2 * C := by
  apply (c2ZeroHolderFamilyCLM hUD u hadd hsmul hC hB hz).opNorm_le_bound
    (by positivity)
  intro a
  change
    ‖c2ZeroHolderOfActualBound hUD (mul_nonneg hC (norm_nonneg a))
      (hB a) (hz a)‖ ≤ (2 * C) * ‖a‖
  simpa only [mul_assoc] using
    c2ZeroHolderOfActualBound_norm_le hUD (mul_nonneg hC (norm_nonneg a))
      (hB a) (hz a)

end RadialPower.SharpSchauder
