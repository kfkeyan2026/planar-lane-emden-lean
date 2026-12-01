import PaperMorseActualSpectralBarrier
import PaperMorseSymmetricReduction
import PaperActualReducedFamilyData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary Construction
open RadialPower.ProjectedLinear RadialPower.LinearBarrier
local notation "E" => PlanarPDE.Plane

/-- At the scalar point of the same physical construction both literal
corrected potentials equal the coefficient of its genuine scalar energy
operator. This is a pointwise identity inside the original domain. -/
theorem sharp_potentials_of_scalar_solution (D:Domain)
    (hb:Bornology.IsBounded D.region)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {N:ℕ} {k₀ k₁ ρ H Cg Cr m:ℝ} {K:Set (Fin N→E)}
    (d:ActualLinearBackground D.isOpen hb hg k₀ k₁ ρ H Cg Cr m K)
    (z:(closure D.region →ᵇ ℝ)×(closure D.region →ᵇ ℝ)) (hκ:d.κ=1)
    {p:ℝ} (hpd:d.p=p) (Z:Solution D p p)
    (hu:EqOn Z.u (fun x=>d.sumU x+closedDatumExtension z.1 x) (closure D.region))
    (hv:EqOn Z.v (fun x=>d.sumV x+closedDatumExtension z.2 x) (closure D.region)) :
    ∀x∈D.region,d.sharpPotentialU z x=p*(Z.u x)^(p-1) ∧
      d.sharpPotentialV z x=p*(Z.u x)^(p-1) := by
  subst p
  have hp:0<d.p:=by linarith [d.hp]
  have huv:=equal_exponent_components D hp Z
  intro x hx
  have hxu:=hu (subset_closure hx)
  have hxv:=hv (subset_closure hx)
  dsimp only at hxu hxv
  have heq:=huv (subset_closure hx)
  constructor
  · dsimp only [ActualLinearBackground.sharpPotentialU]
    rw [←hxv,←heq,max_eq_left (Z.positive_u x hx).le]
  · dsimp only [ActualLinearBackground.sharpPotentialV]
    rw [hκ,one_mul,←hxu,max_eq_left (Z.positive_u x hx).le]

end PlanarArxiv.GroundStateEnergy
