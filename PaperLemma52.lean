import PaperTransportCurveDataClauses
import PaperTransportOriginalClosedFarData
import PaperTransportCanonicalResidualCurve
import TransportTestingCurve
import TransportCoordinateIdentification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open scoped NNReal
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open Set Metric Filter InnerProductSpace
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Geometric MatchingGreen ProjectionCell LinearInverse Residual ProjectedLinear
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A single canonical matching/projection family satisfies all four
transport estimates, the actual closed-domain far remainder C1 parameter bounds,
and genuine invariance under arbitrary spatial paths with the same first jet. -/
theorem actual_original_closed_transport_curve_data {n : ℕ} {Ω : Set Plane}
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
    {χ ζ : ℝ→ℝ} (hχ : ContDiff ℝ 1 χ) (hχnear : ∀ᶠr in 𝓝 (0:ℝ),χ r=1) (hχb : ∀r,|χ r|≤1)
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
          TransportData.ClosedFarEstimates Ω p κ hp hq z RU RV ξ v m d C ∧
          TransportData.CurveIdentities hΩ hb hgraph p κ hp hq z RU RV ξ v χ := by
  dsimp only
  have hsub : K⊆admissibleConfigurations n Ω := by
    intro ξ hξ
    refine ⟨fun i=>hinside ξ hξ i (mem_ball_self (by positivity)),?_⟩
    intro i j hij he
    exact Set.disjoint_left.mp (hsep ξ hξ i j hij) (mem_ball_self (by positivity))
      (he ▸ mem_ball_self (by positivity))
  obtain ⟨U₀,P₀,C,hU₀,hKU₀,hU₀c,hP₀,hC,hdata⟩:=actual_original_transport_closed_far_data hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hσ hσ2 hη hη1 hηm hK hρ hd hinside hsep
    hχ.continuous hχb hχcut hζabs hζone hζcut
  obtain ⟨Up,Pp,hUp,hKUp,_hUpc,_hPp,hprojection⟩:=actual_canonical_projection_curve_hasDerivAt
    hΩ hb hgraph hJ hk₀ hk hm (show 0<4*ρ by positivity) hK hsub hinside
  obtain ⟨Ur,Pr,hUr,hKUr,_hUrc,_hPr,hresidual⟩:=actual_canonical_residual_curve_hasDerivAt
    hΩ hb hgraph hJ hk₀ hk hm (show 0<4*ρ by positivity) hK hsub hinside
  refine ⟨U₀∩(Up∩Ur),max P₀ (max Pp Pr),C,hU₀.inter (hUp.inter hUr),
    fun ξ hξ=>⟨hKU₀ hξ,hKUp hξ,hKUr hξ⟩,(closure_mono inter_subset_left).trans hU₀c,
    hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ hpP hκ
  have hp₀ : P₀≤p:=(le_max_left _ _).trans hpP
  have hpp : Pp≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hpr : Pr≤p:=(le_max_right _ _).trans ((le_max_right _ _).trans hpP)
  obtain ⟨hp,hq,z,RU,RV,hzOn,hz,hfamily,hbound⟩:=hdata p κ hp₀ hκ
  obtain ⟨_hpp,_hqp,zp,_hzpOn,hzp,hpb⟩:=hprojection p κ hpp hκ
  obtain ⟨_hpr,_hqr,zr,_hzrOn,hzr,hrb⟩:=hresidual p κ hpr hκ
  refine ⟨hp,hq,z,RU,RV,hzOn.mono inter_subset_left,fun ξ hξ=>hz ξ hξ.1,
    fun ξ hξ=>hfamily ξ hξ.1,?_⟩
  intro ξ hξ v hv
  refine ⟨(hbound ξ hξ v hv).1,(hbound ξ hξ v hv).2,?_⟩
  let path:=fun t : ℝ=>ξ+t • v
  have ht : Tendsto path (𝓝 0) (𝓝 ξ) := by
    have hc : Continuous path:=by dsimp [path]; fun_prop
    simpa only [path,zero_smul,add_zero] using hc.continuousAt.tendsto (x:=(0:ℝ))
  have hn : ∀ᶠt in 𝓝 (0:ℝ),ActualProjectionSpec hΩ hb hgraph p κ hp hq
      (path t) (z (path t)) (RU (path t)) (RV (path t)) ∧
      ActualHarmonicTailSpec Ω p κ hp hq (path t) (z (path t)) (RU (path t)) (RV (path t)) := by
    filter_upwards [ht.eventually (hU₀.mem_nhds (hKU₀ hξ))] with t htu
    exact hfamily (path t) htu
  have hep : zp =ᶠ[𝓝 ξ] z:=canonical_matching_branches_eventuallyEq hU₀ hUp
    (hKU₀ hξ) (hKUp hξ) z zp (fun y hy=>(hz y hy).2.2.2)
    (fun y hy=>⟨(hzp y hy).2.2.1.le,(hzp y hy).2.1⟩)
  have her : zr =ᶠ[𝓝 ξ] z:=canonical_matching_branches_eventuallyEq hU₀ hUr
    (hKU₀ hξ) (hKUr hξ) z zr (fun y hy=>(hz y hy).2.2.2)
    (fun y hy=>⟨(hzr y hy).2.2.1.le,(hzr y hy).2.1⟩)
  have htrace (za : (Fin n→Plane)→Fin n→ℝ×ℝ) (he : za =ᶠ[𝓝 ξ] z) (j : Fin n) :
      ∀ᶠt in 𝓝 (0:ℝ),ContinuousOn (RU (path t) j) (closure Ω) ∧ ContinuousOn (RV (path t) j) (closure Ω) ∧
      HarmonicOnNhd (RU (path t) j) Ω ∧ HarmonicOnNhd (RV (path t) j) Ω ∧
      EqOn (RU (path t) j) (physicalRemainderU (matchedProfile p κ (za (path t) j).2 hp hq)
        (za (path t) j).1 (path t j)) (frontier Ω) ∧
      EqOn (RV (path t) j) (physicalRemainderV (matchedProfile p κ (za (path t) j).2 hp hq)
        (za (path t) j).1 (path t j)) (frontier Ω) := by
    filter_upwards [hn,he.comp_tendsto ht] with t hs heq
    dsimp only [Function.comp_apply] at heq
    rw [heq]
    have hh:=hs.2 j
    exact ⟨hh.1.continuousOn,hh.2.1.continuousOn,hh.2.2⟩
  have hnearr : ∀ᶠt in 𝓝 (0:ℝ),ActualProjectionSpec hΩ hb hgraph p κ hp hq
      (path t) (zr (path t)) (RU (path t)) (RV (path t)) := by
    filter_upwards [hn,her.comp_tendsto ht] with t hs heq
    dsimp only [Function.comp_apply] at heq
    rw [heq]
    exact hs.1
  constructor
  · intro x hx W X hX hX0
    have hh:=hpb ξ hξ v hv (fun t=>RU (path t)) (fun t=>RV (path t)) (htrace zp hep) x hx W X hX hX0
    have heUX:=matching_transport_germ (v:=v) hep (fun t y zz=>(∑j,matchedProjectionU hΩ hb hgraph p κ hp hq y zz (RU (path t)) j (X t)))
    have heUY:=matching_transport_germ (v:=v) hep (fun t y zz=>(∑j,matchedProjectionU hΩ hb hgraph p κ hp hq y zz (RU (path t)) j (x+t • W)))
    have heVX:=matching_transport_germ (v:=v) hep (fun t y zz=>(∑j,matchedProjectionV hΩ hb hgraph p κ hp hq y zz (RV (path t)) j (X t)))
    have heVY:=matching_transport_germ (v:=v) hep (fun t y zz=>(∑j,matchedProjectionV hΩ hb hgraph p κ hp hq y zz (RV (path t)) j (x+t • W)))
    rw [heUY.deriv_eq,heVY.deriv_eq] at hh
    exact ⟨hh.1.congr_of_eventuallyEq heUX.symm,hh.2.congr_of_eventuallyEq heVX.symm⟩
  · intro x hx W X hX hX0
    have hh:=hrb ξ hξ v hv (fun t=>RU (path t)) (fun t=>RV (path t)) hnearr (htrace zr her) x hx W X hX hX0
    have heUX:=matching_transport_germ (v:=v) her (fun t y zz=>projectedResidualU hΩ hb hgraph p κ hp hq y zz (RU (path t)) (RV (path t)) (X t))
    have heUY:=matching_transport_germ (v:=v) her (fun t y zz=>projectedResidualU hΩ hb hgraph p κ hp hq y zz (RU (path t)) (RV (path t)) (x+t • W))
    have heVX:=matching_transport_germ (v:=v) her (fun t y zz=>projectedResidualV hΩ hb hgraph p κ hp hq y zz (RU (path t)) (RV (path t)) (X t))
    have heVY:=matching_transport_germ (v:=v) her (fun t y zz=>projectedResidualV hΩ hb hgraph p κ hp hq y zz (RU (path t)) (RV (path t)) (x+t • W))
    rw [heUY.deriv_eq,heVY.deriv_eq] at hh
    exact ⟨hh.1.congr_of_eventuallyEq heUX.symm,hh.2.congr_of_eventuallyEq heVX.symm⟩
  · intro i j x W X hX hX0
    let Q : (Fin n→ℝ×ℝ)→L[ℝ]ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj i)
    have hzDiff:=((hz ξ (hKU₀ hξ)).1.differentiableAt (by norm_num))
    have hL : DifferentiableAt ℝ (physicalMatchingL p κ z i) ξ :=
      (Q.differentiableAt.comp ξ hzDiff).const_add (p*concentrationRate κ)
    exact testing_weight_curve_hasDerivAt (physicalMatchingL p κ z i) ξ v hL hχ hχnear i j x W X hX hX0

theorem lemma_5_2 {n : ℕ} {Ω : Set Plane}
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
    {χ ζ : ℝ→ℝ} (hχ : ContDiff ℝ 1 χ) (hχnear : ∀ᶠr in 𝓝 (0:ℝ),χ r=1) (hχb : ∀r,|χ r|≤1)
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
        ∀ξ∈K,∀i : Fin n,∀ℓ : Fin 2,
          TransportData.Estimates hΩ hb hgraph p κ hp hq z RU RV ζ ξ (configurationCoordinateDirection i ℓ) χ m σ η C ∧
          TransportData.ClosedFarEstimates Ω p κ hp hq z RU RV ξ (configurationCoordinateDirection i ℓ) m d C ∧
          TransportData.CurveIdentities hΩ hb hgraph p κ hp hq z RU RV ξ (configurationCoordinateDirection i ℓ) χ := by
  dsimp only
  obtain ⟨U,P,C,hU,hKU,hUc,hP,hC,hh⟩:=actual_original_closed_transport_curve_data hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hσ hσ2 hη hη1 hηm hK hρ hd hinside hsep
    hχ hχnear hχb hχcut hζabs hζone hζcut
  refine ⟨U,P,C,hU,hKU,hUc,hP,hC,?_⟩
  intro p κ hpP hκ
  obtain ⟨hp,hq,z,RU,RV,hzOn,hz,hfamily,hall⟩:=hh p κ hpP hκ
  exact ⟨hp,hq,z,RU,RV,hzOn,hz,hfamily,fun ξ hξ i ℓ=>hall ξ hξ
    (configurationCoordinateDirection i ℓ) (by rw [configurationCoordinateDirection_norm])⟩

end PlanarArxiv.Construction
