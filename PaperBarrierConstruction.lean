import LinearBarrierConstruction
import PaperBarrierPoisson
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open scoped NNReal
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearBarrier RadialPower.ProjectedLinear
open PlanarPDE.NormalizedBoundary BoundaryGeometry.HolderGeometry
open Residual Matching Geometric ProjectionCell MatchingGreen ProjectionWeak
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem exists_barrier_base {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1) (n : ℕ) :
    ∃ (w : Plane→ℝ) (C : ℝ),0<C ∧
      ContDiffOn ℝ 2 w (closure Ω) ∧ IsH01Poisson Ω (fun _=>1) w ∧
      EqOn w (fun _=>0) (frontier Ω) ∧
      ∀ (σ R : ℝ) (δ : Fin n→ℝ) (ξ : Fin n→Plane),0≤σ→0<R→
        (∀i,0<δ i)→∀x∈exteriorDomain Ω R δ ξ,
          ContDiffAt ℝ 2 (barrier w σ R δ ξ) x ∧
          1≤barrier w σ R δ ξ x ∧ barrier w σ R δ ξ x≤C ∧
          -Laplacian.laplacian (barrier w σ R δ ξ) x=
            1+∑i,σ^2*(R*δ i)^σ*‖x-ξ i‖^(-2-σ) := by
  obtain ⟨w,C,hC,hw,hP,hz,hLap,hb⟩ := exists_classical_torsion hΩ hΩb hgraph hholder hα hα1
  refine ⟨w,1+C+n,by positivity,hw,hP,hz,?_⟩
  intro σ R δ ξ hσ hR hδ x hx
  have hxΩ := hx.1
  have hxn (i : Fin n) : x≠ξ i := by
    have hh : 0<‖x-ξ i‖ := (mul_pos hR (hδ i)).trans (hx.2 i)
    exact sub_ne_zero.mp (norm_pos_iff.mp hh)
  have hwx : ContDiffAt ℝ 2 w x := (hw x (subset_closure hxΩ)).contDiffAt
    (mem_of_superset (hΩ.mem_nhds hxΩ) subset_closure)
  have hbds := barrier_bounds (hb x (subset_closure hxΩ)).1
    (hb x (subset_closure hxΩ)).2 hσ hR hδ (fun i=>(hx.2 i).le)
  exact ⟨barrier_contDiffAt hwx hR hδ hxn,hbds.1,hbds.2,
    barrier_negative_laplacian hwx (hLap x hxΩ) hR hδ hxn⟩

end PlanarArxiv.Construction
