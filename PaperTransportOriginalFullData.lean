import PaperTransportOriginalDataClauses
import PaperTransportFullProjectionTransport
import PaperTransportProjectionFamilySupply
import PaperTransportResidualDifferentiability
import PaperTransportCanonicalHarmonicC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open scoped NNReal
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open Set Metric Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Geometric MatchingGreen ProjectionCell LinearInverse Residual ProjectedLinear
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- One actual projection family and one canonical matching branch satisfy
all four quantitative transport clauses and the closed-domain harmonic jets.
The separate far-field ordinary spatial clause is supplied independently. -/
theorem actual_original_transport_data {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u σ η : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁) (hm : 2 < m)
    (hσ : 0≤σ) (hσ2 : σ≤2) (hη : 0<η) (hη1 : η<1) (hηm : η ≤ m - 2 - σ)
    {K : Set (Fin n→Plane)} (hK : IsCompact K) {ρ : ℝ} (hρ : 0<ρ)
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
          TransportData.Estimates hΩ hb hgraph p κ hp hq z RU RV ζ ξ v χ m σ η C := by
  dsimp only
  have hsub : K⊆admissibleConfigurations n Ω := by
    intro ξ hξ
    refine ⟨fun i=>hinside ξ hξ i (mem_ball_self (by positivity)),?_⟩
    intro i j hij he
    exact Set.disjoint_left.mp (hsep ξ hξ i j hij) (mem_ball_self (by positivity))
      (he ▸ mem_ball_self (by positivity))
  obtain ⟨Uc,Pc,Cc,hUc,hKUc,hUcc,hPc,hCc,hcell⟩:=
    actual_canonical_cutoff_transport_bound hΩ hb hgraph hk₀ hk hK hsub hρ hsep hζabs hζone hζcut
  obtain ⟨Ut,Pt,Ct,hUt,hKUt,_hUtc,_hPt,hCt,htest⟩:=
    actual_matching_transport_testing hΩ hb hgraph hk₀ hk hK hsub hρ hσ2 hsep hχ hχb hχcut hζone hζcut
  obtain ⟨Up,Pp,Cp,hUp,hKUp,_hUpc,_hPp,hCp,hproj⟩:=
    actual_full_global_projection_transport hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hK hρ hinside hsep hζabs hζone hζcut
  obtain ⟨Ur,Pr,Cr,hUr,hKUr,_hUrc,_hPr,hCr,hres⟩:=
    actual_full_residual_transport hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hσ hη hη1 hηm hK hρ hinside hsep hζabs hζone hζcut
  obtain ⟨Uh,Ph,Ch,hUh,hKUh,_hUhc,_hPh,hCh,hjets⟩:=
    actual_canonical_harmonic_remainder_C1 hΩ hb hgraph hJ hk₀ hk hm
      (show 0<4*ρ by positivity) hK hsub hinside
  let U:=Uc∩(Ut∩(Up∩(Ur∩Uh)))
  let P:=max Pc (max Pt (max Pp (max Pr (max Ph (max 3 (3/k₀))))))
  let C:=Cc+Ct+2*Cp+Cr+Ch
  have hCcC : Cc≤C:=by dsimp [C]; linarith
  have hCtC : Ct≤C:=by dsimp [C]; linarith
  have hCpC : 2*Cp≤C:=by dsimp [C]; linarith
  have hCrC : Cr≤C:=by dsimp [C]; linarith
  have hChC : Ch≤C:=by dsimp [C]; linarith
  refine ⟨U,P,C,hUc.inter (hUt.inter (hUp.inter (hUr.inter hUh))),
    fun ξ hξ=>⟨hKUc hξ,hKUt hξ,hKUp hξ,hKUr hξ,hKUh hξ⟩,
    (closure_mono inter_subset_left).trans hUcc,hPc.trans_le (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro p κ hpP hκ
  have hpc : Pc≤p:= (le_max_left _ _).trans hpP
  have hpt : Pt≤p:= (le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hpp : Pp≤p:= (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))
  have hpr : Pr≤p:= (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP)))
  have hph : Ph≤p:= (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))))
  have hplast : max 3 (3/k₀)≤p:= (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))))
  have hp3 : 3≤p:=(le_max_left _ _).trans hplast
  have hq3 : 3≤κ*p := by
    have hh : 3≤k₀*p := by simpa only [mul_comm] using (div_le_iff₀ hk₀).mp ((le_max_right _ _).trans hplast)
    exact hh.trans (mul_le_mul_of_nonneg_right hκ.1 (by linarith))
  obtain ⟨hp,hq,z,hzOn,hz,hcb⟩:=hcell p κ hpc hκ
  obtain ⟨_hpt1,_hqt1,zt,_hztOn,hzt,htb⟩:=htest p κ hpt hκ
  obtain ⟨_hpp1,_hqp1,zp,_hzpOn,hzp,hpb⟩:=hproj p κ hpp hκ
  obtain ⟨_hpr1,_hqr1,zr,_hzrOn,hzr,hrb⟩:=hres p κ hpr hκ
  obtain ⟨_hph1,_hqh1,zh,_hzhOn,hzh,hhb⟩:=hjets p κ hph hκ
  obtain ⟨RU,RV,hfamily⟩:=actual_projection_family_exists hΩ hb hgraph hholder hα₀ hα₀1 p κ hp hq
    (by linarith) (by linarith) z
  refine ⟨hp,hq,z,RU,RV,hzOn.mono inter_subset_left,fun ξ hξ=>hz ξ hξ.1,
    fun ξ hξ=>hfamily ξ (hUcc (subset_closure hξ.1)).1,?_⟩
  intro ξ hξ v hv
  let path:=fun t : ℝ=>ξ+t • v
  let X:=fun (x : Plane) (t : ℝ)=>x+t • configurationTransportVelocity ζ ξ v x
  have ht : Tendsto path (𝓝 0) (𝓝 ξ) := by
    have hc : Continuous path:=by dsimp [path]; fun_prop
    simpa only [path,zero_smul,add_zero] using hc.continuousAt.tendsto (x:=(0:ℝ))
  have hn:=actual_projection_family_along_curve hΩ hb hgraph p κ hp hq z RU RV hfamily ξ v (hsub hξ).1
  have het : zt =ᶠ[𝓝 ξ] z:=canonical_matching_branches_eventuallyEq hUc hUt
    (hKUc hξ) (hKUt hξ) z zt (fun y hy=>(hz y hy).2.2.2)
    (fun y hy=>⟨(hzt y hy).2.le,(hzt y hy).1⟩)
  have hep : zp =ᶠ[𝓝 ξ] z:=canonical_matching_branches_eventuallyEq hUc hUp
    (hKUc hξ) (hKUp hξ) z zp (fun y hy=>(hz y hy).2.2.2)
    (fun y hy=>⟨(hzp y hy).2.2.1.le,(hzp y hy).2.1⟩)
  have her : zr =ᶠ[𝓝 ξ] z:=canonical_matching_branches_eventuallyEq hUc hUr
    (hKUc hξ) (hKUr hξ) z zr (fun y hy=>(hz y hy).2.2.2)
    (fun y hy=>⟨(hzr y hy).2.2.1.le,(hzr y hy).2.1⟩)
  have heh : zh =ᶠ[𝓝 ξ] z:=canonical_matching_branches_eventuallyEq hUc hUh
    (hKUc hξ) (hKUh hξ) z zh (fun y hy=>(hz y hy).2.2.2)
    (fun y hy=>⟨(hzh y hy).2.2.1.le,(hzh y hy).2.1⟩)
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
  have hpair (x : Plane) (hx : x∈Ω) :
      HasDerivAt (TransportData.projectionU hΩ hb hgraph p κ hp hq z RU ζ ξ v x)
        (deriv (TransportData.projectionU hΩ hb hgraph p κ hp hq z RU ζ ξ v x) 0) 0 ∧
      HasDerivAt (TransportData.projectionV hΩ hb hgraph p κ hp hq z RV ζ ξ v x)
        (deriv (TransportData.projectionV hΩ hb hgraph p κ hp hq z RV ζ ξ v x) 0) 0 ∧
      |deriv (TransportData.projectionU hΩ hb hgraph p κ hp hq z RU ζ ξ v x) 0|+
      |deriv (TransportData.projectionV hΩ hb hgraph p κ hp hq z RV ζ ξ v x) 0|≤Cp/p := by
    obtain ⟨hdu,hdv,hbound⟩:=hpb ξ hξ v hv (fun t=>RU (path t)) (fun t=>RV (path t)) (htrace zp hep) x hx
    have heu:=matching_transport_germ (v:=v) hep
      (fun t y zz=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq y zz (RU (path t)) j (X x t))
    have hev:=matching_transport_germ (v:=v) hep
      (fun t y zz=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq y zz (RV (path t)) j (X x t))
    have hdu':=hdu.congr_of_eventuallyEq heu.symm
    have hdv':=hdv.congr_of_eventuallyEq hev.symm
    rw [heu.deriv_eq] at hdu'
    rw [hev.deriv_eq] at hdv'
    rw [heu.deriv_eq,hev.deriv_eq] at hbound
    exact ⟨hdu',hdv',hbound⟩
  have hnearr : ∀ᶠt in 𝓝 (0:ℝ),ActualProjectionSpec hΩ hb hgraph p κ hp hq
      (path t) (zr (path t)) (RU (path t)) (RV (path t)) := by
    filter_upwards [hn,her.comp_tendsto ht] with t hs he
    dsimp only [Function.comp_apply] at he
    rw [he]
    exact hs.1
  have hresbound:=hrb ξ hξ v hv (fun t=>RU (path t)) (fun t=>RV (path t)) hnearr (htrace zr her)
  have hduEq : (fun x=>deriv (fun t=>projectedResidualU hΩ hb hgraph p κ hp hq
      (path t) (zr (path t)) (RU (path t)) (RV (path t)) (X x t)) 0)=
      (fun x=>deriv (TransportData.residualU hΩ hb hgraph p κ hp hq z RU RV ζ ξ v x) 0) := by
    funext x
    exact (matching_transport_germ (v:=v) her
      (fun t y zz=>projectedResidualU hΩ hb hgraph p κ hp hq y zz (RU (path t)) (RV (path t)) (X x t))).deriv_eq
  have hdvEq : (fun x=>deriv (fun t=>projectedResidualV hΩ hb hgraph p κ hp hq
      (path t) (zr (path t)) (RU (path t)) (RV (path t)) (X x t)) 0)=
      (fun x=>deriv (TransportData.residualV hΩ hb hgraph p κ hp hq z RU RV ζ ξ v x) 0) := by
    funext x
    exact (matching_transport_germ (v:=v) her
      (fun t y zz=>projectedResidualV hΩ hb hgraph p κ hp hq y zz (RU (path t)) (RV (path t)) (X x t))).deriv_eq
  dsimp only at hresbound
  rw [hduEq,hdvEq,her.eq_of_nhds] at hresbound
  refine ⟨fun j=>((hcb ξ hξ j).1).trans hCcC,
    fun x hx=>⟨(hpair x hx).1,(hpair x hx).2.1⟩,?_,?_,?_,?_,?_⟩
  · have hh:=paired_starGauge_bound (w:=fun _=>1) (show 0≤Cp/p by positivity)
      (fun _ _=>zero_lt_one) (fun x hx=>by simpa only [div_one] using (hpair x hx).2.2)
    refine ⟨by simpa only [div_one] using hh.1,by simpa only [div_one] using hh.2.1,?_⟩
    exact hh.2.2.trans (by simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hCpC (by linarith))
  · intro x hx
    have hnear : ∀ᶠt in 𝓝 (0:ℝ),X x t∈Ω ∧ ActualProjectionSpec hΩ hb hgraph p κ hp hq
        (path t) (z (path t)) (RU (path t)) (RV (path t)) := by
      have htX : Tendsto (X x) (𝓝 0) (𝓝 x) := by
        have hc : ContinuousAt (X x) 0:=by dsimp [X]; fun_prop
        simpa only [X,zero_smul,add_zero] using hc.tendsto
      filter_upwards [hn,htX.eventually (hΩ.mem_nhds hx)] with t hs ht'
      exact ⟨ht',hs.1⟩
    exact actual_projected_residual_hasDerivAt hΩ hb hgraph p κ hp hq path (fun t=>z (path t))
      (fun t=>RU (path t)) (fun t=>RV (path t)) (X x) 0 hnear
      (fun j=>((hcb ξ hξ j).2 v hv x hx).2.2.1.differentiableAt)
      (fun j=>((hcb ξ hξ j).2 v hv x hx).2.2.2.1.differentiableAt)
      (hpair x hx).1.differentiableAt (hpair x hx).2.1.differentiableAt
  · refine ⟨?_,?_,?_⟩
    · convert hresbound.1 using 1
      congr 1
      funext x
      exact congrArg (fun a : ℝ=>|a| / residualWeight σ (fun j=>Real.exp (-physicalMatchingL p κ z j ξ)) ξ x) (congr_fun hduEq x).symm
    · convert hresbound.2.1 using 1
      congr 1
      funext x
      exact congrArg (fun a : ℝ=>|a| / residualWeight σ (fun j=>Real.exp (-physicalMatchingL p κ z j ξ)) ξ x) (congr_fun hdvEq x).symm
    · exact hresbound.2.2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCrC (by positivity)) (by linarith))
  · intro i j
    obtain ⟨Qdot,hQc,hQi,hQd,hQb⟩:=htb ξ hξ i j v hv
    refine ⟨Qdot,hQc,hQi,?_,?_⟩
    · intro x
      have he:=matching_transport_germ (v:=v) het
        (fun t y zz=>translationTestingWeight χ (Real.exp (-(p*concentrationRate κ+(zz i).1))) (y i) j (X x t))
      exact (hQd x).congr_of_eventuallyEq he.symm
    · dsimp only [physicalMatchingL] at hQb ⊢
      rw [het.eq_of_nhds] at hQb
      exact hQb.trans hCtC
  · intro j
    obtain ⟨DU,DV,hDU,hDV,hd⟩:=hhb ξ hξ j v hv (fun t=>RU (path t) j) (fun t=>RV (path t) j) (htrace zh heh j)
    refine ⟨DU,DV,hDU,hDV,?_⟩
    intro x hx
    have hh:=hd x hx
    refine ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,?_,?_⟩
    · exact hh.2.2.2.2.1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hChC (by positivity)) (by linarith))
    · have hvv:=hh.2.2.2.2.2
      simp only [path,zero_smul,add_zero] at hvv
      exact hvv.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hChC (by positivity)) (by linarith))

end PlanarArxiv.Construction
