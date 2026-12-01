import PaperCentersNormalizedBackgroundC2
import PaperCentersNormalizedCorrectionC2
import CentersMatchedProfileC2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric RadialShooting
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem triple_jet_bound {f g h:E→ℝ} {x:E} {n:ℕ}
    (hf:ContDiffAt ℝ n f x) (hg:ContDiffAt ℝ n g x) (hh:ContDiffAt ℝ n h x) :
    ‖iteratedFDeriv ℝ n (fun y=>f y+g y+h y) x‖≤
      ‖iteratedFDeriv ℝ n f x‖+‖iteratedFDeriv ℝ n g x‖+‖iteratedFDeriv ℝ n h x‖ := by
  rw [fun_iteratedFDeriv_add_apply (hf.add hg) hh,fun_iteratedFDeriv_add_apply hf hg]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

/-- The manuscript's fixed-ball normalized C2 expansion, for the identical
actual matching/correction family, uniformly before choosing p, kappa or centers. -/
theorem actual_family_inner_profile_C2_rate {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg σ η M Cc R:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone:∀s,0 ≤ s→s ≤ ρ→χ s=1) (hcut:∀s,3*ρ ≤ s→χ s=0)
    (hM:0 < M) (hCc:0 ≤ Cc) (hR:0 < R) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧ ∀p:ℝ,P ≤ p→
      ∀a:ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,
      ∀t:Icc k₀ k₁ × K,∀i:Fin N,
        let L:=(a.d t).p*concentrationRate (a.d t).κ+((a.d t).z i).1
        let δ:=Real.exp (-L)
        let A:=amplitudeU p ((t.1:ℝ)*p) L
        let B:=amplitudeV p ((t.1:ℝ)*p) L
        let b:=globalSolution (massRatioParameter globalSolution t.1)
        let eU:=fun y:E=>((t.1:ℝ)*p)*(a.correctedU t ((a.d t).ξ i+δ•y)/A-1)-b.u ‖y‖
        let eV:=fun y:E=>p*(a.correctedV t ((a.d t).ξ i+δ•y)/B-1)-b.v ‖y‖
        MapsTo (fun y:E=>(a.d t).ξ i+δ•y) (ball 0 (2*R)) Ω ∧
        ContDiffOn ℝ 2 eU (ball 0 (2*R)) ∧ ContDiffOn ℝ 2 eV (ball 0 (2*R)) ∧
        ∀y∈closedBall (0:E) R,∀n:ℕ,n ≤ 2→
          ‖iteratedFDeriv ℝ n eU y‖+‖iteratedFDeriv ℝ n eV y‖ ≤ C/p := by
  obtain ⟨Pb,Cb,hPb,hCb,hbg⟩:=actual_normalized_background_C2_rate hΩ hb hgraph hJ hk₀ hk
    (by linarith) hρ hH hCg hCg hinside hsep hR
  obtain ⟨Pc,Cc',hPc,hCc',hcorr⟩:=actual_family_normalized_correction_C2_rate hΩ hb hgraph hholder hα₀ hα₀1
    hJ hk₀ hk hm hρ hH hCg hK hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ hnear hone hcut hM hCc hR
  obtain ⟨Pf,Cf,hPf,hCf,hprof⟩:=actual_matched_profile_C2_rate hJ hk₀ hk hH hR.le
  refine ⟨Pb+Pc+Pf,Cb+Cc'+Cf,by positivity,by positivity,?_⟩
  intro p hp a t i L δ A B b eU eV
  have hpB:Pb≤(a.d t).p:=by rw [a.hdp]; linarith
  have hpC:Pc≤p:=by linarith
  have hpF:Pf≤p:=by linarith
  have hb':=hbg (a.d t) hpB i
  have hc':=hcorr p hpC a t i
  have hf':=hprof (a.d t).p (a.d t).κ ((a.d t).z i).2
    (by rw [a.hdp]; exact hpF) (a.d t).hκ ((a.d t).hz i).2 (a.d t).hp (a.d t).hq
  let sol:=matchedProfile (a.d t).p (a.d t).κ ((a.d t).z i).2 (a.d t).hp (a.d t).hq
  let fU:=fun y:E=>sol.u ‖y‖-b.u ‖y‖
  let fV:=fun y:E=>sol.v ‖y‖-b.v ‖y‖
  let gU:=fun y:E=>((t.1:ℝ)*p/A)*(a.d t).localBackgroundRemainderU i ((a.d t).ξ i+δ•y)
  let gV:=fun y:E=>(p/B)*(a.d t).localBackgroundRemainderV i ((a.d t).ξ i+δ•y)
  let hU:=fun y:E=>((t.1:ℝ)*p/A)*closedDatumExtension (a.z t).1 ((a.d t).ξ i+δ•y)
  let hV:=fun y:E=>(p/B)*closedDatumExtension (a.z t).2 ((a.d t).ξ i+δ•y)
  have hbu:(globalSolution (massRatioParameter globalSolution (a.d t).κ)).u=b.u:=
    congrArg (fun k:ℝ=>(globalSolution (massRatioParameter globalSolution k)).u) (a.hdk t)
  have hbv:(globalSolution (massRatioParameter globalSolution (a.d t).κ)).v=b.v:=
    congrArg (fun k:ℝ=>(globalSolution (massRatioParameter globalSolution k)).v) (a.hdk t)
  have hfU:ContDiff ℝ 2 fU:=by simpa only [fU,sol,hbu] using hf'.1
  have hfV:ContDiff ℝ 2 fV:=by simpa only [fV,sol,hbv] using hf'.2.1
  have hgU:ContDiffOn ℝ 2 gU (ball 0 (2*R)):=by
    simpa only [gU,A,δ,L,a.hdp,a.hdk] using hb'.2.1
  have hgV:ContDiffOn ℝ 2 gV (ball 0 (2*R)):=by
    simpa only [gV,B,δ,L,a.hdp,a.hdk] using hb'.2.2.1
  have hhU:ContDiffOn ℝ 2 hU (ball 0 (2*R)):=hc'.1.mono (ball_subset_ball (by linarith))
  have hhV:ContDiffOn ℝ 2 hV (ball 0 (2*R)):=hc'.2.1.mono (ball_subset_ball (by linarith))
  have hform:=actual_normalized_background_formulas (a.d t) i
  have heU:eU=(fun y=>fU y+gU y+hU y):=by
    funext y
    have hh:((t.1:ℝ)*p/A)*(a.d t).sumU ((a.d t).ξ i+δ•y)-(t.1:ℝ)*p=sol.u ‖y‖+gU y:=by
      simpa only [A,δ,L,gU,sol,a.hdp,a.hdk] using congrFun hform.1 y
    dsimp only [eU,fU,gU,hU,ActualReducedFamily.correctedU]
    change ((t.1:ℝ)*p)*(((a.d t).sumU _+closedDatumExtension (a.z t).1 _)/A-1)-b.u ‖y‖=_
    dsimp only [gU] at hh
    linear_combination hh
  have heV:eV=(fun y=>fV y+gV y+hV y):=by
    funext y
    have hh:(p/B)*(a.d t).sumV ((a.d t).ξ i+δ•y)-p=sol.v ‖y‖+gV y:=by
      simpa only [B,δ,L,gV,sol,a.hdp,a.hdk] using congrFun hform.2 y
    dsimp only [eV,fV,gV,hV,ActualReducedFamily.correctedV]
    change p*(((a.d t).sumV _+closedDatumExtension (a.z t).2 _)/B-1)-b.v ‖y‖=_
    dsimp only [gV] at hh
    linear_combination hh
  refine ⟨hb'.1,?_,?_,?_⟩
  · rw [heU]; exact (hfU.contDiffOn.add hgU).add hhU
  · rw [heV]; exact (hfV.contDiffOn.add hgV).add hhV
  intro y hy n hn
  have hyn:‖y‖≤R:=by simpa only [mem_closedBall,dist_zero_right] using hy
  have hy2:y∈ball (0:E) (2*R):=by
    rw [mem_ball,dist_zero_right]
    linarith
  have hn':(n:ℕ∞ω)≤2:=by exact_mod_cast hn
  have hfbound:‖iteratedFDeriv ℝ n fU y‖+‖iteratedFDeriv ℝ n fV y‖≤Cf/p:=by
    simpa only [fU,fV,sol,hbu,hbv,a.hdp] using hf'.2.2 y hyn n hn
  have hgbound:‖iteratedFDeriv ℝ n gU y‖+‖iteratedFDeriv ℝ n gV y‖≤Cb/p:=by
    simpa only [gU,gV,A,B,δ,L,a.hdp,a.hdk] using hb'.2.2.2 y hy n hn
  have hhbound:‖iteratedFDeriv ℝ n hU y‖+‖iteratedFDeriv ℝ n hV y‖≤Cc'/p:=hc'.2.2 y hy n hn
  rw [heU,heV]
  have hu:=triple_jet_bound (hfU.contDiffAt.of_le hn')
    ((hgU.contDiffAt (isOpen_ball.mem_nhds hy2)).of_le hn')
    ((hhU.contDiffAt (isOpen_ball.mem_nhds hy2)).of_le hn')
  have hv:=triple_jet_bound (hfV.contDiffAt.of_le hn')
    ((hgV.contDiffAt (isOpen_ball.mem_nhds hy2)).of_le hn')
    ((hhV.contDiffAt (isOpen_ball.mem_nhds hy2)).of_le hn')
  calc
    _≤Cf/p+Cb/p+Cc'/p:=by linarith
    _=(Cb+Cc'+Cf)/p:=by ring

end PlanarArxiv.Construction
