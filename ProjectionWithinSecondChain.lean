import ProjectionClassicalChartTransport
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- Actual second chain rule on unique-differentiability sets, including
boundary points. Both sides are genuine iterated within derivatives. -/
theorem iteratedFDerivWithin_two_comp
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set E} {T : Set F} (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {f : E → F} {g : F → G} (hf : ContDiffOn ℝ 2 f S) (hg : ContDiffOn ℝ 2 g T)
    (hmap : MapsTo f S T) {x : E} (hx : x ∈ S) (v w : E) :
    iteratedFDerivWithin ℝ 2 (g ∘ f) S x ![v,w] =
      fderivWithin ℝ g T (f x) (iteratedFDerivWithin ℝ 2 f S x ![v,w])+
        iteratedFDerivWithin ℝ 2 g T (f x)
          ![fderivWithin ℝ f S x v,fderivWithin ℝ f S x w] := by
  have hdf : ContDiffOn ℝ 1 (fderivWithin ℝ f S) S := hf.fderivWithin hS (by norm_num)
  have hdg : ContDiffOn ℝ 1 (fderivWithin ℝ g T) T := hg.fderivWithin hT (by norm_num)
  have hfirst : EqOn (fderivWithin ℝ (g ∘ f) S)
      (fun y => (fderivWithin ℝ g T (f y)).comp (fderivWithin ℝ f S y)) S := by
    intro y hy
    exact fderivWithin_comp y (hg.differentiableOn (by norm_num) (f y) (hmap hy))
      (hf.differentiableOn (by norm_num) y hy) hmap (hS y hy)
  have houter := ((hdg.differentiableOn (by norm_num) (f x) (hmap hx)).hasFDerivWithinAt).comp x
    ((hf.differentiableOn (by norm_num) x hx).hasFDerivWithinAt) hmap
  have hinner := (hdf.differentiableOn (by norm_num) x hx).hasFDerivWithinAt
  have hactual := (houter.clm_comp hinner).congr' hfirst hx
  rw [iteratedFDerivWithin_two_apply (g ∘ f) hS hx,
    hactual.fderivWithin (hS x hx),
    iteratedFDerivWithin_two_apply f hS hx,
    iteratedFDerivWithin_two_apply g hT (hmap hx)]
  rfl

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
