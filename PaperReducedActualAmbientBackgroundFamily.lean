import ReducedActualAmbientBackgroundFamily
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedActualBackgroundJointC1
import PaperTransportActualMatching
import ProjectionParameterShift
import PaperNonlinearClosedBackground

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedC1
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge TransportCorrection ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A given actual background family in the canonical tube has a genuine
ambient matching/projection representative on the interior of its compact
set. Its literal complete value/gradient field is jointly C1. All identities
hold on the whole compact set; no parameter regularity of the chosen
harmonic representatives is postulated. -/
theorem actual_ambient_background_family {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg Cr m l u:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hH:0≤H)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω) :
    ∃P:ℝ,0<P ∧ ∀p≥P,
    ∀d:(Icc k₀ k₁×K)→ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
    (∀t,(d t).p=p) → (∀t,(d t).κ=t.1) → (∀t,(d t).ξ=t.2) →
    (∀t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
      (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2‖≤1) →
    ∀κ:Icc k₀ k₁,
    ∃(hp:1<p) (hq:1<(κ:ℝ)*p) (z:(Fin N→E)→Fin N→ℝ×ℝ)
      (RU RV:(Fin N→E)→Fin N→E→ℝ),
      ContDiffOn ℝ 1 z (interior K) ∧
      (∀ξ:K,(d (κ,ξ)).z=z ξ) ∧
      (∀ξ:K,∀j,physicalMatchingS p κ z j ξ∈Icc l u) ∧
      (∀ξ∈interior K,
        matchingSystem p κ (canonicalRobin hΩ hb hgraph)
          (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) ξ (z ξ)=0 ∧
        ‖z ξ-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
          (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) ξ‖<1) ∧
      (∀ξ:K,ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ (z ξ) (RU ξ) (RV ξ)) ∧
      let PU:=fun ξ x=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq ξ (z ξ) (RU ξ) j x
      let PV:=fun ξ x=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq ξ (z ξ) (RV ξ) j x
      (∀ξ:K,PU ξ=(d (κ,ξ)).sumU ∧ PV ξ=(d (κ,ξ)).sumV) ∧
      ContDiffOn ℝ 1 (fun w:(Fin N→E)×E=>
        ((PU w.1 w.2,PV w.1 w.2),
         (DeGiorgi.smoothGradField (PU w.1) w.2,DeGiorgi.smoothGradField (PV w.1) w.2)))
        (interior K×ˢΩ) := by
  classical
  obtain ⟨U,P₀,C,_hU,hKU,_hUc,hP₀,_hC,hmatch⟩ :=
    actual_differentiated_matching hΩ hb hgraph hk₀ hk hK hsub
  obtain ⟨P₁,_hP₁,hjoint⟩ := actual_background_joint_field_contDiffOn (N:=N) hΩ hb hgraph hJ hk₀
  obtain ⟨P₂,_hP₂,hshift⟩ := hJ.uniform_shift hk₀ hk hH
  refine ⟨max P₀ (max P₁ P₂),hP₀.trans_le (le_max_left _ _),?_⟩
  intro p hp d hdp hdk hdx htube κ
  have hp₀:P₀≤p := (le_max_left _ _).trans hp
  have hp₁:P₁≤p := ((le_max_left _ _).trans (le_max_right _ _)).trans hp
  have hp₂:P₂≤p := ((le_max_right _ _).trans (le_max_right _ _)).trans hp
  obtain ⟨hp1,hq1,z,hz,hzspec,_hbound⟩ := hmatch p κ hp₀ κ.property
  have hez (ξ:K) : (d (κ,ξ)).z=z ξ := by
    apply (hzspec ξ (hKU ξ.property)).2.2.2
    · exact htube (κ,ξ)
    · simpa only [hdp,hdk,hdx] using (d (κ,ξ)).hmatch
  let RU:(Fin N→E)→Fin N→E→ℝ := fun ξ=>if h:ξ∈K then (d (κ,⟨ξ,h⟩)).RU else 0
  let RV:(Fin N→E)→Fin N→E→ℝ := fun ξ=>if h:ξ∈K then (d (κ,⟨ξ,h⟩)).RV else 0
  have hRU (ξ:K) : RU ξ=(d (κ,ξ)).RU := by simp only [RU,dif_pos ξ.property]
  have hRV (ξ:K) : RV ξ=(d (κ,ξ)).RV := by simp only [RV,dif_pos ξ.property]
  have hzI : ContDiffOn ℝ 1 z (interior K) := hz.mono (interior_subset.trans hKU)
  have hs (ξ:K) (j:Fin N) : physicalMatchingS p κ z j ξ∈Icc l u := by
    have hh := hshift p κ ((d (κ,ξ)).z j).2 hp₂ κ.property ((d (κ,ξ)).hz j).2
    simpa only [hez,physicalMatchingS] using hh
  have hspec (ξ:K) : ActualProjectionSpec hΩ hb hgraph p κ hp1 hq1 ξ (z ξ) (RU ξ) (RV ξ) := by
    simpa only [hdp,hdk,hdx,hez,hRU,hRV] using (d (κ,ξ)).hspec
  refine ⟨hp1,hq1,z,RU,RV,hzI,hez,hs,?_,hspec,?_⟩
  · intro ξ hξ
    exact ⟨(hzspec ξ (hKU (interior_subset hξ))).2.1,
      (hzspec ξ (hKU (interior_subset hξ))).2.2.1⟩
  · dsimp only
    constructor
    · intro ξ
      constructor <;> funext x <;>
        simp only [ActualLinearBackground.sumU,ActualLinearBackground.sumV,hdp,hdk,hdx,hez,hRU,hRV]
    · exact hjoint p hp₁ κ κ.property hp1 hq1 (interior K) isOpen_interior z hzI
        (fun ξ hξ j=>hs ⟨ξ,interior_subset hξ⟩ j) RU RV
        (fun ξ hξ=>hspec ⟨ξ,interior_subset hξ⟩)

end PlanarArxiv.Construction
