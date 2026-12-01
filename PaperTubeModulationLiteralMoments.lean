import TubeModulationGramEquiv
import PaperTubeModulationBackgroundSupply
import TubeModulationMomentCalculus

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory
open scoped BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeModulation
open Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Literal original-domain moments of the chosen approximate background. -/
theorem BackgroundFamilySupply.modulation_moment_eq_integral
    {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg Cr m : ℝ} {K : Set (Fin N → E)}
    {d : K → ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K}
    {χ ζ : ℝ → ℝ} {σ η Cd : ℝ}
    (F : BackgroundFamilySupply d χ ζ σ η Cd) (ξ : K)
    (z : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (μ : Fin N×Fin 2) :
    modulationMomentMap (closedIntegralCLM hΩ hb) z F.Q F.B ξ μ =
      ∫x in Ω,(d ξ).testingWeight χ μ x*
        (closedDatumExtension z.1 x+closedDatumExtension z.2 x-((d ξ).sumU x+(d ξ).sumV x)) := by
  rw [modulationMomentMap,closedIntegralCLM_apply]
  apply setIntegral_congr_fun hΩ.measurableSet
  intro x hx
  rw [closedDatumExtension_apply _ x (subset_closure hx)]
  simp only [BoundedContinuousFunction.mul_apply,BoundedContinuousFunction.sub_apply,
    BoundedContinuousFunction.add_apply,F.hQbase,F.hBbase]
  rw [closedDatumExtension_apply _ x (subset_closure hx),
    closedDatumExtension_apply _ x (subset_closure hx)]
  rfl

end PlanarArxiv.Construction
