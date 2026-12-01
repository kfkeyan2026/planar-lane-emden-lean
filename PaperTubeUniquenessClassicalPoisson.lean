import TubeUniquenessArchonEnlargedBall
import PaperConstructedNondegenerateClassicalKernel

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
open scoped ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeUniqueness
open ProjectedLinear ProjectionWeak Nondegenerate
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- An original positive classical Dirichlet pair is a true all-H01 pair.
Only interior C2 and continuity up to the boundary are assumed. -/
theorem classical_positive_pair_isH01Poisson {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) {U V : E → ℝ}
    (hU2 : ContDiffOn ℝ 2 U Ω) (hV2 : ContDiffOn ℝ 2 V Ω)
    (hUc : ContinuousOn U (closure Ω)) (hVc : ContinuousOn V (closure Ω))
    (hU0 : EqOn U (fun _=>0) (frontier Ω)) (hV0 : EqOn V (fun _=>0) (frontier Ω))
    (hpos : ∀x∈Ω,0 < U x ∧ 0 < V x)
    (he : ∀x∈Ω,-Laplacian.laplacian U x=(V x)^p ∧
      -Laplacian.laplacian V x=(U x)^q) :
    IsH01Poisson Ω (fun x=>(V x)^p) U ∧
    IsH01Poisson Ω (fun x=>(U x)^q) V ∧
    ContDiffOn ℝ 1 U (closure Ω) ∧ ContDiffOn ℝ 1 V (closure Ω) := by
  have hFp : ContinuousOn (fun x=>(V x)^p) (closure Ω) :=
    hVc.rpow_const (fun _ _=>Or.inr (by linarith))
  have hFq : ContinuousOn (fun x=>(U x)^q) (closure Ω) :=
    hUc.rpow_const (fun _ _=>Or.inr (by linarith))
  have hFp1 : ContDiffOn ℝ 1 (fun x=>(V x)^p) Ω :=
    (hV2.of_le (by norm_num)).rpow_const_of_ne (fun x hx=>(hpos x hx).2.ne')
  have hFq1 : ContDiffOn ℝ 1 (fun x=>(U x)^q) Ω :=
    (hU2.of_le (by norm_num)).rpow_const_of_ne (fun x hx=>(hpos x hx).1.ne')
  have hPU := classical_C1_source_dirichlet_weak hΩ hb hg hU2 hUc hU0 hFp hFp1
    (fun x hx=>(he x hx).1)
  have hPV := classical_C1_source_dirichlet_weak hΩ hb hg hV2 hVc hV0 hFq hFq1
    (fun x hx=>(he x hx).2)
  exact ⟨hPU,hPV,(continuous_forcing_weak_solution_C1 hΩ hb hg hFp hPU hUc).1,
    (continuous_forcing_weak_solution_C1 hΩ hb hg hFq hPV hVc).1⟩

end PlanarArxiv.Construction
