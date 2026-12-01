import LinearC1Equicontinuity
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Metric
open scoped BoundedContinuousFunction
namespace RadialPower.ProjectedLinear
open SignedGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual closed-domain C1 bounds give compact closure in the uniform norm.
The extensions are only C1 within the true closure, including its boundary. -/
theorem closed_domain_C1_precompact {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (A : Set (closure Ω →ᵇ ℝ)) {M : ℝ}
    (hA : ∀ g∈A, ∃ f : E → ℝ, ContDiffOn ℝ 1 f (closure Ω) ∧
      (∀x : closure Ω, f x=g x) ∧
      ∀x∈closure Ω, |f x|+‖fderivWithin ℝ f (closure Ω) x‖≤M) :
    IsCompact (closure A) := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  choose f hf he hbound using (fun g : A => hA g g.property)
  have hder (g : A) (x : E) (hx : x∈closure Ω) :
      ‖fderivWithin ℝ (f g) (closure Ω) x‖≤M := by
    have := hbound g x hx
    linarith [abs_nonneg (f g x)]
  have heq : (fun (g : A) (x : closure Ω) => f g x) =
      ((↑) : A → closure Ω → ℝ) := by
    funext g x
    exact he g x
  have hequi := closed_domain_C1_equicontinuous hΩ hgraph f hf hder
  rw [heq] at hequi
  apply BoundedContinuousFunction.arzela_ascoli (Icc (-|M|) |M|) isCompact_Icc A ?_ hequi
  intro g x hg
  obtain ⟨F,_hF,hFe,hFb⟩ := hA g hg
  have hval : |g x|≤|M| := by
    rw [←hFe x]
    exact ((le_add_of_nonneg_right (norm_nonneg _)).trans (hFb x x.property)).trans
      (le_abs_self M)
  exact abs_le.mp hval

end RadialPower.ProjectedLinear
