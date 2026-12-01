import PaperNonlinearClosedBackground
import LinearClosedDirichletGraphBridge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
open scoped BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open RadialPower PlanarPDE.NormalizedBoundary
open NonlinearFixedPoint LinearInverse ProjectedLinear Geometric ProjectionWeak Residual
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual projected background is the fixed Dirichlet operator
applied to the literal finite sum of cell sources. This identity also
fixes the source used when differentiating the background in BCF. -/
theorem actual_background_fixed_dirichlet_sources
    {N : ℕ} {Ω : Set Plane} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg Cr m : ℝ} {K : Set (Fin N → Plane)}
    (d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (G : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ)) (hG : ClosedDirichletGraph G)
    (FU FV : closure Ω →ᵇ ℝ)
    (hFU : ∀ x : closure Ω, FU x = ∑ j,
      (max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^d.p)
    (hFV : ∀ x : closure Ω, FV x = ∑ j,
      (max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^(d.κ*d.p)) :
    d.closedU = G FU ∧ d.closedV = G FV := by
  classical
  let fU (j : Fin N) (x : Plane) :=
    (max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^d.p
  let fV (j : Fin N) (x : Plane) :=
    (max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^(d.κ*d.p)
  have hfU (j : Fin N) : ContinuousOn (fU j) (closure Ω) :=
    (((matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z j).2.continuous.max
      continuous_const).rpow_const (fun _ => Or.inr (zero_lt_one.trans d.hp).le)).continuousOn
  have hfV (j : Fin N) : ContinuousOn (fV j) (closure Ω) :=
    (((matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z j).1.continuous.max
      continuous_const).rpow_const (fun _ => Or.inr (zero_lt_one.trans d.hq).le)).continuousOn
  let gu (j : Fin N) := closedContinuousDatum hb (fU j) (hfU j)
  let gv (j : Fin N) := closedContinuousDatum hb (fV j) (hfV j)
  have heU : FU = ∑ j,gu j := by
    ext x
    rw [BoundedContinuousFunction.sum_apply,hFU]
    rfl
  have heV : FV = ∑ j,gv j := by
    ext x
    rw [BoundedContinuousFunction.sum_apply,hFV]
    rfl
  have hpu (j : Fin N) (x : closure Ω) :
      matchedProjectionU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU j x = G (gu j) x :=
    (hG (gu j) (fU j)
      (matchedProjectionU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU j)
      (fun _ _ => rfl) (d.hspec j).2.2.1.continuousOn).mpr (d.hspec j).1 x
  have hpv (j : Fin N) (x : closure Ω) :
      matchedProjectionV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV j x = G (gv j) x :=
    (hG (gv j) (fV j)
      (matchedProjectionV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV j)
      (fun _ _ => rfl) (d.hspec j).2.2.2.1.continuousOn).mpr (d.hspec j).2.1 x
  constructor
  · rw [heU,map_sum]
    ext x
    rw [BoundedContinuousFunction.sum_apply]
    change (∑ j, matchedProjectionU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU j x) = _
    exact Finset.sum_congr rfl (fun j _ => hpu j x)
  · rw [heV,map_sum]
    ext x
    rw [BoundedContinuousFunction.sum_apply]
    change (∑ j, matchedProjectionV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV j x) = _
    exact Finset.sum_congr rfl (fun j _ => hpv j x)

end PlanarArxiv.Construction
