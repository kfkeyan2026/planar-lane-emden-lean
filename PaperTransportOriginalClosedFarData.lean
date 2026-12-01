import PaperTransportOriginalFullData
import PaperTransportClosedFarRemainder
import PaperTransportCanonicalFarTailC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open scoped NNReal
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open Set Metric Filter
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Geometric MatchingGreen ProjectionCell LinearInverse Residual ProjectedLinear
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- All four quantitative transport clauses and both actual closed-domain remainder C1
parameter conclusions use one canonical branch and one chosen projection family. -/
theorem actual_original_transport_closed_far_data {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u σ η : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁) (hm : 2 < m)
    (hσ : 0≤σ) (hσ2 : σ≤2) (hη : 0<η) (hη1 : η<1) (hηm : η ≤ m - 2 - σ)
    {K : Set (Fin n→Plane)} (hK : IsCompact K) {ρ : ℝ} (hρ : 0<ρ) {d : ℝ} (hd : 0<d)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {χ ζ : ℝ→ℝ} (hχ : Continuous χ) (hχb : ∀r,|χ r|≤1)
    (hχcut : ∀r,2*ρ≤r → χ r=0) (hζabs : ∀r≥0,|ζ r|≤1)
    (hζone : ∀r,0≤r → r≤13*ρ/4 → ζ r=1) (hζcut : ∀r,7*ρ/2≤r → ζ r=0) :
    let R:=canonicalRobin hΩ hb hgraph
    let G:=fun x ξ=>canonicalGreen hΩ hb hgraph (x,ξ)
    ∃ (U : Set (Fin n→Plane)) (P C : ℝ),
      IsOpen U ∧ K⊆U ∧ closure U⊆admissibleConfigurations n Ω ∧ 0<P ∧ 0<C ∧
      ∀p κ : ℝ,P≤p → κ∈Icc k₀ k₁ →
      ∃ (hp : 1<p) (hq : 1<κ*p) (z : (Fin n→Plane)→Fin n→ℝ×ℝ)
        (RU RV : (Fin n→Plane)→Fin n→Plane→ℝ),
        ContDiffOn ℝ 1 z U ∧
        (∀ξ∈U,ContDiffAt ℝ 1 z ξ ∧ matchingSystem p κ R G ξ (z ξ)=0 ∧
          ‖z ξ-leadingConfiguration κ R G ξ‖<1 ∧
          ∀y : Fin n→ℝ×ℝ,‖y-leadingConfiguration κ R G ξ‖≤1 →
            matchingSystem p κ R G ξ y=0 → y=z ξ) ∧
        (∀ξ∈U,ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ (z ξ) (RU ξ) (RV ξ) ∧
          ActualHarmonicTailSpec Ω p κ hp hq ξ (z ξ) (RU ξ) (RV ξ)) ∧
        ∀ξ∈K,∀v : Fin n→Plane,‖v‖≤1 →
          TransportData.Estimates hΩ hb hgraph p κ hp hq z RU RV ζ ξ v χ m σ η C ∧
          TransportData.ClosedFarEstimates Ω p κ hp hq z RU RV ξ v m d C := by
  dsimp only
  have hsub : K⊆admissibleConfigurations n Ω := by
    intro ξ hξ
    refine ⟨fun i=>hinside ξ hξ i (mem_ball_self (by positivity)),?_⟩
    intro i j hij he
    exact Set.disjoint_left.mp (hsep ξ hξ i j hij) (mem_ball_self (by positivity))
      (he ▸ mem_ball_self (by positivity))
  obtain ⟨R₀,_hR₀,hRbound⟩:=hb.closure.exists_pos_norm_le
  obtain ⟨U₀,P₀,C₀,hU₀,hKU₀,hU₀c,hP₀,hC₀,hdata⟩:=actual_original_transport_data hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hσ hσ2 hη hη1 hηm hK hρ hinside hsep hχ hχb hχcut hζabs hζone hζcut
  obtain ⟨Ut,Pt,Ct,hUt,hKUt,_hUtc,_hPt,hCt,htail⟩:=actual_canonical_far_tail_C1
    (rMax:=2*R₀) hΩ hb hgraph hJ hk₀ hk hm hd hK hsub
  refine ⟨U₀∩Ut,max P₀ Pt,C₀+Ct,hU₀.inter hUt,
    fun ξ hξ=>⟨hKU₀ hξ,hKUt hξ⟩,(closure_mono inter_subset_left).trans hU₀c,
    hP₀.trans_le (le_max_left _ _),add_pos hC₀ hCt,?_⟩
  intro p κ hpP hκ
  obtain ⟨hp,hq,z,RU,RV,hzOn,hz,hfamily,hbound⟩:=hdata p κ ((le_max_left _ _).trans hpP) hκ
  obtain ⟨_hpt,_hqt,zt,_hztOn,hzt,ht⟩:=htail p κ ((le_max_right _ _).trans hpP) hκ
  refine ⟨hp,hq,z,RU,RV,hzOn.mono inter_subset_left,fun ξ hξ=>hz ξ hξ.1,
    fun ξ hξ=>hfamily ξ hξ.1,?_⟩
  intro ξ hξ v hv
  have hdataξ:=hbound ξ hξ v hv
  refine ⟨TransportData.Estimates.mono hΩ hb hgraph p κ hp hq z RU RV ζ ξ v hdataξ (by linarith),?_⟩
  have he : zt =ᶠ[𝓝 ξ] z:=canonical_matching_branches_eventuallyEq hU₀ hUt
    (hKU₀ hξ) (hKUt hξ) z zt (fun y hy=>(hz y hy).2.2.2)
    (fun y hy=>⟨(hzt y hy).2.2.1.le,(hzt y hy).2.1⟩)
  have hpath : Tendsto (fun t : ℝ=>ξ+t • v) (𝓝 0) (𝓝 ξ) := by
    have hc : Continuous (fun t : ℝ=>ξ+t • v):=by fun_prop
    simpa only [zero_smul,add_zero] using hc.continuousAt.tendsto (x:=(0:ℝ))
  have hR : ∀j,∀ᶠt in 𝓝 (0:ℝ),ContDiffOn ℝ 1 (RU (ξ+t • v) j) (closure Ω) ∧
      ContDiffOn ℝ 1 (RV (ξ+t • v) j) (closure Ω) := by
    intro j
    filter_upwards [hpath.eventually (hU₀.mem_nhds (hKU₀ hξ))] with t ht'
    have hs:=(hfamily (ξ+t • v) ht').2 j
    exact ⟨hs.1.of_le (by norm_num),hs.2.1.of_le (by norm_num)⟩
  have hfar : TransportData.ClosedFarEstimates Ω p κ hp hq z RU RV ξ v m d (Ct+C₀) := by
    apply TransportData.closed_far_remainder_of_actual_jets hΩ hb hgraph p κ hp hq z RU RV ζ χ ξ v hd hdataξ hR
    intro j
    obtain ⟨DU,DV,hDU,hDV,hjets⟩:=ht ξ hξ j v hv
    refine ⟨DU,DV,hDU,hDV,?_⟩
    intro x hx hdist
    have hmax : ‖x-ξ j‖≤2*R₀ := (norm_sub_le _ _).trans (by
      linarith [hRbound x hx,hRbound (ξ j) (subset_closure ((hsub hξ).1 j))])
    have hj:=hjets x hdist hmax
    have heU : (fun t : ℝ=>physicalRemainderU (matchedProfile p κ (zt (ξ+t • v) j).2 hp hq)
        (zt (ξ+t • v) j).1 ((ξ+t • v) j)) =ᶠ[𝓝 0]
        (fun t : ℝ=>physicalRemainderU (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
        (z (ξ+t • v) j).1 ((ξ+t • v) j)) := by
      filter_upwards [hpath.eventually he] with t he'
      rw [he']
    have heV : (fun t : ℝ=>physicalRemainderV (matchedProfile p κ (zt (ξ+t • v) j).2 hp hq)
        (zt (ξ+t • v) j).1 ((ξ+t • v) j)) =ᶠ[𝓝 0]
        (fun t : ℝ=>physicalRemainderV (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
        (z (ξ+t • v) j).1 ((ξ+t • v) j)) := by
      filter_upwards [hpath.eventually he] with t he'
      rw [he']
    refine ⟨hj.1.congr_of_eventuallyEq (heU.mono (fun _ h=>(congrFun h x).symm)),
      hj.2.1.congr_of_eventuallyEq (heV.mono (fun _ h=>(congrFun h x).symm)),
      hj.2.2.1.congr_of_eventuallyEq (heU.mono (fun _ h=>(congrArg (fun f=>fderiv ℝ f x) h).symm)),
      hj.2.2.2.1.congr_of_eventuallyEq (heV.mono (fun _ h=>(congrArg (fun f=>fderiv ℝ f x) h).symm)),
      hj.2.2.2.2⟩
  simpa only [add_comm Ct C₀] using hfar

end PlanarArxiv.Construction
