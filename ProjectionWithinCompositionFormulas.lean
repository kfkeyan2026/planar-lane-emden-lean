import ProjectionWithinSecondChain

set_option autoImplicit false
noncomputable section
open Set
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual within derivatives of a composition with an ambient C2 map.
The inner map uses ordinary derivatives, the outer map retains its actual
boundary derivatives. -/
theorem within_composition_two_formulas {S T : Set E}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {g : E → E} (hg : ContDiff ℝ 2 g) (hmap : MapsTo g S T)
    {v : E → ℝ} (hv : ContDiffOn ℝ 2 v T) :
    ContDiffOn ℝ 2 (v ∘ g) S ∧
    (∀ x ∈ S,fderivWithin ℝ (v ∘ g) S x =
      (fderivWithin ℝ v T (g x)).comp (fderiv ℝ g x)) ∧
    (∀ x ∈ S,∀ a b : E,iteratedFDerivWithin ℝ 2 (v ∘ g) S x ![a,b] =
      fderivWithin ℝ v T (g x) (iteratedFDeriv ℝ 2 g x ![a,b])+
        iteratedFDerivWithin ℝ 2 v T (g x) ![fderiv ℝ g x a,fderiv ℝ g x b]) := by
  refine ⟨hv.comp hg.contDiffOn hmap,?_,?_⟩
  · intro x hx
    exact ((hv.differentiableOn (by norm_num) _ (hmap hx)).hasFDerivWithinAt.comp x
      ((hg.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt) hmap).fderivWithin (hS x hx)
  · intro x hx a b
    rw [iteratedFDerivWithin_two_comp hS hT hg.contDiffOn hv hmap hx,
      iteratedFDerivWithin_eq_iteratedFDeriv hS hg.contDiffAt hx,
      (hg.differentiable (by norm_num) x).fderivWithin (hS x hx)]

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
