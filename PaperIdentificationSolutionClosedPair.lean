import PaperTubeUniqueRepresentation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
open RadialPower.ProjectedLinear RadialPower.TubeUniqueness
local notation "Plane" => PlanarPDE.Plane

def solutionClosedPair {D:Domain} {p q:ℝ} (Z:Solution D p q) :
    (closure D.region→ᵇℝ)×(closure D.region→ᵇℝ):=
  (closedContinuousDatum (D.compact.isBounded.subset subset_closure) Z.u Z.continuous_u,
   closedContinuousDatum (D.compact.isBounded.subset subset_closure) Z.v Z.continuous_v)

theorem solutionClosedPair_positive {D:Domain} {p q:ℝ} (Z:Solution D p q) :
    PositiveClassicalPair D.region p q (solutionClosedPair Z):=
  ⟨Z.u,Z.v,fun _=>⟨rfl,rfl⟩,
    fun x hx=>(Z.smooth_u x hx).contDiffWithinAt,
    fun x hx=>(Z.smooth_v x hx).contDiffWithinAt,
    Z.continuous_u,Z.continuous_v,Z.boundary_u,Z.boundary_v,
    fun x hx=>⟨Z.positive_u x hx,Z.positive_v x hx⟩,
    fun x hx=>⟨Z.equation_u x hx,Z.equation_v x hx⟩⟩

theorem solutionClosedPair_eq_fields_iff {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {N:ℕ} {k₀ k₁ ρ H Cg m η Ccorr Cforce p q:ℝ}
    {χ:ℝ→ℝ} {K:Set (Fin N→Plane)}
    (A:ActualC1ReducedFamily D.isOpen (D.compact.isBounded.subset subset_closure)
      hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ K)
    (κ:Icc k₀ k₁) (ξ:K) (Z:Solution D p q) :
    solutionClosedPair Z=(A.a (κ,ξ)).correctedClosedPair ↔
      EqOn Z.u (A.uf κ ξ) (closure D.region) ∧ EqOn Z.v (A.vf κ ξ) (closure D.region) := by
  constructor
  · intro he
    constructor
    · intro x hx
      have hh:=congrArg (fun w:((closure D.region→ᵇℝ)×(closure D.region→ᵇℝ))=>w.1 ⟨x,hx⟩) he
      change Z.u x=(A.d (κ,ξ)).sumU x+(A.a (κ,ξ)).φ x at hh
      exact hh.trans ((A.hfields κ ξ).1 hx).symm
    · intro x hx
      have hh:=congrArg (fun w:((closure D.region→ᵇℝ)×(closure D.region→ᵇℝ))=>w.2 ⟨x,hx⟩) he
      change Z.v x=(A.d (κ,ξ)).sumV x+(A.a (κ,ξ)).ψ x at hh
      exact hh.trans ((A.hfields κ ξ).2 hx).symm
  · rintro ⟨hu,hv⟩
    apply Prod.ext
    · apply BoundedContinuousFunction.ext
      intro x
      exact (hu x.property).trans ((A.hfields κ ξ).1 x.property)
    · apply BoundedContinuousFunction.ext
      intro x
      exact (hv x.property).trans ((A.hfields κ ξ).2 x.property)

end PlanarArxiv.Multicore
