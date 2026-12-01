import PaperTransportResidualCurveInvariance
import TransportMatchedCellCurve

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Geometric ProjectionCell Residual MatchingGreen LinearInverse
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Genuine finite-profile calculus supplies all cell jets in the residual
curve identity. Only the corresponding actual projected-sum curve identity
remains as an interface to the harmonic projection calculation. -/
theorem uniform_matched_residual_curve_hasDerivAt
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀) :
    ∃P : ℝ,1<P ∧ ∀p≥P,∀κ∈Icc k₀ k₁,∀hp : 1<p,∀hq : 1<κ*p,
    ∀n : ℕ,∀Ω : Set Plane,∀hΩ : IsOpen Ω,∀hb : Bornology.IsBounded Ω,
    ∀hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x,
    ∀z : (Fin n→Plane)→Fin n→ℝ×ℝ,∀ξ v : Fin n→Plane,
    DifferentiableAt ℝ z ξ → (∀j,physicalMatchingS p κ z j ξ∈Icc l u) →
    ∀RU RV : ℝ→Fin n→Plane→ℝ,
    (∀ᶠt in 𝓝 (0:ℝ),ActualProjectionSpec hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v)) (RU t) (RV t)) →
    ∀x∈Ω,∀W : Plane,
    (∀Z : ℝ→Plane,HasDerivAt Z W 0 → Z 0=x →
      HasDerivAt (fun t=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v)) (RU t) j (Z t))
        (deriv (fun t=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v)) (RU t) j (x+t • W)) 0) 0 ∧
      HasDerivAt (fun t=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v)) (RV t) j (Z t))
        (deriv (fun t=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v)) (RV t) j (x+t • W)) 0) 0) →
    ∀X : ℝ→Plane,HasDerivAt X W 0 → X 0=x →
      HasDerivAt (fun t=>projectedResidualU hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v)) (RU t) (RV t) (X t))
        (deriv (fun t=>projectedResidualU hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v)) (RU t) (RV t) (x+t • W)) 0) 0 ∧
      HasDerivAt (fun t=>projectedResidualV hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v)) (RU t) (RV t) (X t))
        (deriv (fun t=>projectedResidualV hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v)) (RU t) (RV t) (x+t • W)) 0) 0 := by
  obtain ⟨P,hP,hcell⟩:=actual_matched_cell_curve_hasDerivAt hJ hk₀
  refine ⟨P,hP,?_⟩
  intro p hpP κ hκ hp hq n Ω hΩ hb hgraph z ξ v hz hs RU RV hnear x hx W hproj X hX hX0
  let Y:=fun t : ℝ=>x+t • W
  have hY : HasDerivAt Y W 0 := by
    simpa only [Y,one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const W).const_add x
  have hY0 : Y 0=x:=by simp [Y]
  have hnearX : ∀ᶠt in 𝓝 (0:ℝ),X t∈Ω ∧
      ActualProjectionSpec hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v)) (RU t) (RV t) := by
    have hmem:=hX.continuousAt.preimage_mem_nhds (hΩ.mem_nhds (hX0 ▸ hx))
    filter_upwards [hnear,hmem] with t hs' ht
    exact ⟨ht,hs'⟩
  have hnearY : ∀ᶠt in 𝓝 (0:ℝ),Y t∈Ω ∧
      ActualProjectionSpec hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v)) (RU t) (RV t) := by
    have hmem:=hY.continuousAt.preimage_mem_nhds (hΩ.mem_nhds (hY0 ▸ hx))
    filter_upwards [hnear,hmem] with t hs' ht
    exact ⟨ht,hs'⟩
  have hcX:=fun j=>hcell p hpP κ hκ hp hq n z ξ hz j (hs j) v x W X hX hX0
  have hcY:=fun j=>hcell p hpP κ hκ hp hq n z ξ hz j (hs j) v x W Y hY hY0
  have hpX:=hproj X hX hX0
  have hpY:=hproj Y hY hY0
  exact actual_projected_residual_same_curve_jet hΩ hb hgraph p κ hp hq
    (fun t=>ξ+t • v) (fun t=>z (ξ+t • v)) RU RV X Y 0 (hX0.trans hY0.symm)
    hnearX hnearY (fun j=>(hcX j).1) (fun j=>(hcX j).2)
    (fun j=>(hcY j).1.differentiableAt) (fun j=>(hcY j).2.differentiableAt)
    hpX.1 hpX.2 hpY.1.differentiableAt hpY.2.differentiableAt

end PlanarArxiv.Construction
