import PaperNonlinearFixedPointForcing
import PaperNonlinearCorrectedPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint
open Set
open scoped BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open LinearInverse ProjectedLinear ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual closed-space forcing gives precisely the positive-part
projected system for the same correction and shared multipliers. -/
theorem actual_closed_fixed_point_poisson {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg Cr m:ℝ} {K:Set (Fin N→E)}
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    {χ:ℝ→ℝ} (hχ:Continuous χ)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (c:Fin N×Fin 2→ℝ)
    (hs:let F:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c) :
    let U:=fun x:E=>d.sumU x+closedDatumExtension z.1 x
    let V:=fun x:E=>d.sumV x+closedDatumExtension z.2 x
    let Q:=fun x:E=>∑j,c j*d.testingWeight χ j x
    IsH01Poisson Ω (fun x=>(max (V x) 0)^d.p+Q x) U ∧
    IsH01Poisson Ω (fun x=>(max (U x) 0)^(d.κ*d.p)+Q x) V ∧
    ContDiffOn ℝ 1 U (closure Ω) ∧ ContDiffOn ℝ 1 V (closure Ω) ∧
    EqOn U (fun _=>0) (frontier Ω) ∧ EqOn V (fun _=>0) (frontier Ω) := by
  obtain ⟨hf,hg⟩:=actual_closed_nonlinear_forcing_identity d z
  exact actual_corrected_projected_poisson hΩ hb hgraph d hχ hs hf hg

end PlanarArxiv.Construction
