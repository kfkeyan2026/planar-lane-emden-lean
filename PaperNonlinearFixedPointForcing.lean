import PaperNonlinearClosedBackground

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint
open scoped NNReal
open Set
open scoped BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open Residual ProjectedLinear LinearInverse Geometric ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual forcing passed to the Banach inverse is exactly the printed
residual-plus-remainder forcing on the original physical domain. -/
theorem actual_closed_nonlinear_forcing_identity {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) :
    let F:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
    (∀x∈Ω,closedDatumExtension F.1 x=
      -projectedResidualU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU d.RV x+
        physicalNonlinearRemainder d.p (d.sumV x) (closedDatumExtension z.2 x)) ∧
    (∀x∈Ω,closedDatumExtension F.2 x=
      -projectedResidualV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU d.RV x+
        physicalNonlinearRemainder (d.κ*d.p) (d.sumU x) (closedDatumExtension z.1 x)) := by
  dsimp only
  constructor
  · intro x hx
    simp only [closedDatumExtension_apply _ x (subset_closure hx),Prod.fst_add,Prod.fst_neg,
      closedNonlinearPair,ActualLinearBackground.closedResidual,
      BoundedContinuousFunction.add_apply,BoundedContinuousFunction.neg_apply,
      closedContinuousDatum_apply,closedNonlinearRemainder_apply,
      ActualLinearBackground.closedV]
    rw [d.residual_eq_original.1 hx]
  · intro x hx
    simp only [closedDatumExtension_apply _ x (subset_closure hx),Prod.snd_add,Prod.snd_neg,
      closedNonlinearPair,ActualLinearBackground.closedResidual,
      BoundedContinuousFunction.add_apply,BoundedContinuousFunction.neg_apply,
      closedContinuousDatum_apply,closedNonlinearRemainder_apply,
      ActualLinearBackground.closedU]
    rw [d.residual_eq_original.2 hx]

end PlanarArxiv.Construction
