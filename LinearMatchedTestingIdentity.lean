import LinearUniformMultiplierEstimate
import LinearActualKernelRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set
open scoped BigOperators
namespace RadialPower.LinearInverse
open ProjectedLinear Geometric Residual ProjectionCell
  ProjectionBoundaryRegularity.ClassicalBridge

/-- The exact matched finite profiles give the same literal physical cells
as the PDE-testing construction, with no asymptotic replacement. -/
theorem matched_physical_cells_identity {n : ℕ} (p κ : ℝ)
    (hp : 1 < p) (hq : 1 < κ*p) (ξ : Fin n→GramPlane)
    (z : Fin n→ℝ×ℝ) (i : Fin n) :
    physicalRadialComponent (amplitudeU p (κ*p) (p*concentrationRate κ+(z i).1))
      (κ*p) (Real.exp (-(p*concentrationRate κ+(z i).1))) (ξ i)
      (matchedProfile p κ (z i).2 hp hq).u = matchedCellU p κ hp hq ξ z i ∧
    physicalRadialComponent (amplitudeV p (κ*p) (p*concentrationRate κ+(z i).1))
      p (Real.exp (-(p*concentrationRate κ+(z i).1))) (ξ i)
      (matchedProfile p κ (z i).2 hp hq).v = matchedCellV p κ hp hq ξ z i :=
  ⟨rfl,rfl⟩

/-- The two physical potential errors in the swapped weak testing formula
are exactly the accepted Lemma3.1 discrepancy; only order and signs inside
absolute values differ. No discrepancy estimate is assumed. -/
theorem matched_physical_potential_discrepancy {n : ℕ} {Ω : Set GramPlane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1 < p) (hq : 1 < κ*p) (ξ : Fin n→GramPlane)
    (z : Fin n→ℝ×ℝ) (RU RV : Fin n→GramPlane→ℝ) (i : Fin n) (x : GramPlane) :
    |physicalPotentialDifferenceU (matchedProfile p κ (z i).2 hp hq)
      (p*concentrationRate κ+(z i).1) (ξ i)
      (projectedPotentialV hΩ hb hgraph p κ hp hq ξ z RU) x|+
    |physicalPotentialDifferenceV (matchedProfile p κ (z i).2 hp hq)
      (p*concentrationRate κ+(z i).1) (ξ i)
      (projectedPotentialU hΩ hb hgraph p κ hp hq ξ z RV) x| =
      localPotentialDiscrepancy hΩ hb hgraph p κ hp hq ξ z RU RV i x := by
  dsimp only [physicalPotentialDifferenceU,physicalPotentialDifferenceV,
    localPotentialDiscrepancy,physicalRadialComponent,matchedCellU,matchedCellV]
  exact (add_comm _ _).trans (congrArg₂ (·+·) (abs_sub_comm _ _) (abs_sub_comm _ _))

/-- The literal all-centre multiplier sum is unchanged when the matched
pair z=(ell,t) is passed to the physical weak-testing interface. -/
theorem matched_physical_multiplier_source {n : ℕ} (χ : ℝ→ℝ) (p κ : ℝ)
    (ξ : Fin n→GramPlane) (z : Fin n→ℝ×ℝ) (c : Fin n×Fin 2→ℝ) :
    matchedMultiplierSource χ p κ ξ z c =
      physicalMultiplierSource p κ (fun i=>(z i).1) χ ξ c := rfl

end RadialPower.LinearInverse
#print axioms RadialPower.LinearInverse.matched_physical_cells_identity
#print axioms RadialPower.LinearInverse.matched_physical_potential_discrepancy
#print axioms RadialPower.LinearInverse.matched_physical_multiplier_source
