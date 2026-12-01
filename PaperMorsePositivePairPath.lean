import PaperMorseActualPath
import PaperMorseSymmetricReduction
import PaperConstructedNondegenerateConclusion
import TubeUniquenessOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ENNReal BoundedContinuousFunction
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear
open RadialPower.TubeUniqueness Construction

/-- A literal positive classical closed pair supplies an original solution,
with no choice of its boundary values or any extra Sobolev hypothesis. -/
theorem positive_pair_solution_exists (D:Domain) {p q:ℝ}
    {z:(closure D.region →ᵇ ℝ)×(closure D.region →ᵇ ℝ)}
    (hz:PositiveClassicalPair D.region p q z):
    ∃Z:Solution D p q,∀x:closure D.region,z.1 x=Z.u x ∧z.2 x=Z.v x:=by
  obtain ⟨U,V,he,hU,hV,hUc,hVc,hU0,hV0,hpos,hPDE⟩:=hz
  exact ⟨{
    u:=U
    v:=V
    continuous_u:=hUc
    continuous_v:=hVc
    smooth_u:=fun x hx=>(hU x hx).contDiffAt (D.isOpen.mem_nhds hx)
    smooth_v:=fun x hx=>(hV x hx).contDiffAt (D.isOpen.mem_nhds hx)
    positive_u:=fun x hx=>(hpos x hx).1
    positive_v:=fun x hx=>(hpos x hx).2
    boundary_u:=fun x hx=>hU0 hx
    boundary_v:=fun x hx=>hV0 hx
    equation_u:=fun x hx=>(hPDE x hx).1
    equation_v:=fun x hx=>(hPDE x hx).2},he⟩

/-- Closed positive pairs on the same connected parameter space inherit
index constancy from their actual classical kernels. All operator hypotheses
are discharged by the actual Green and energy constructions. -/
theorem positive_pair_connected_index (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {X:Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (p q:X→ℝ) (hp:∀t,2≤p t) (hq:∀t,2≤q t)
    (hpc:Continuous p) (hqc:Continuous q)
    (z:X→(closure D.region →ᵇ ℝ)×(closure D.region →ᵇ ℝ)) (hz:Continuous z)
    (hpair:∀t,PositiveClassicalPair D.region (p t) (q t) (z t))
    (U V:X→PlanarPDE.Plane→ℝ)
    (he:∀t,∀x:closure D.region,(z t).1 x=U t x ∧(z t).2 x=V t x)
    (hker:∀t,OriginalDirichletNondegenerate D.region (p t) (q t) (U t) (V t)):
    ∃Z:∀t,Solution D (p t) (q t),
      (∀t,∀x:closure D.region,(z t).1 x=(Z t).u x ∧(z t).2 x=(Z t).v x) ∧
      ∃d:ℕ,∀t,IsGreatest (PaperRelativeIndex.negativeDimensions
        (physicalQ D (Z t) (hp t) (hq t))) d:=by
  classical
  choose Z hZ using fun t=>positive_pair_solution_exists D (hpair t)
  have hU:Continuous (fun t=>closedContinuousDatum (D.compact.isBounded.subset subset_closure)
      (Z t).u (Z t).continuous_u):=by
    apply hz.fst.congr
    intro t
    ext x
    exact (hZ t x).1
  have hV:Continuous (fun t=>closedContinuousDatum (D.compact.isBounded.subset subset_closure)
      (Z t).v (Z t).continuous_v):=by
    apply hz.snd.congr
    intro t
    ext x
    exact (hZ t x).2
  have hker':∀t,ClassicalNondegenerate D (Z t):=by
    intro t u v hu hv huc hvc hu0 hv0 heq
    apply (hker t).classical_kernel u v hu hv huc hvc hu0 hv0
    intro x hx
    have hxu:(Z t).u x=U t x:=(hZ t ⟨x,subset_closure hx⟩).1.symm.trans
      (he t ⟨x,subset_closure hx⟩).1
    have hxv:(Z t).v x=V t x:=(hZ t ⟨x,subset_closure hx⟩).2.symm.trans
      (he t ⟨x,subset_closure hx⟩).2
    simpa only [hxu,hxv] using heq x hx
  exact ⟨Z,hZ,actual_connected_schur_index D hg p q hp hq hpc hqc Z hU hV hker'⟩

end PlanarArxiv.GroundStateEnergy
