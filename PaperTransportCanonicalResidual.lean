import PaperTransportCanonicalCoreSource
import PaperTransportCanonicalFarSource
import PaperTransportCanonicalProjectionGlobal
import PaperTransportActualExteriorPowers
import PaperTransportActualGlobalAssembly

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open scoped NNReal
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open Set Metric Filter RadialShooting
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Geometric MatchingGreen ProjectionCell LinearInverse Residual
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The original Laplacian residual has its weighted transport bound on a
single canonical matching branch. The core, far-cell and exterior projected
source estimates are all proved internally. Only genuine transport estimates
for the same harmonic remainders remain as explicit upstream data. -/
theorem actual_canonical_residual_transport_from_harmonic {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u σ η Cr : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁) (hm : 2 < m)
    (hσ : 0≤σ) (hη : 0<η) (hη1 : η<1) (hηm : η ≤ m - 2 - σ) (hCr : 0≤Cr)
    {K : Set (Fin n→Plane)} (hK : IsCompact K) {ρ : ℝ} (hρ : 0<ρ)
    (hinside : ∀ ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {ζ : ℝ→ℝ} (hζabs : ∀r≥0,|ζ r|≤1)
    (hζone : ∀r,0≤r → r≤13*ρ/4 → ζ r=1) (hζcut : ∀r,7*ρ/2≤r → ζ r=0) :
    let R:=canonicalRobin hΩ hb hgraph
    let G:=fun x ξ=>canonicalGreen hΩ hb hgraph (x,ξ)
    ∃ (U : Set (Fin n→Plane)) (P C : ℝ),
      IsOpen U ∧ K⊆U ∧ closure U⊆admissibleConfigurations n Ω ∧ 0<P ∧ 0<C ∧
      ∀p κ : ℝ,P≤p → κ∈Icc k₀ k₁ →
      ∃ (hp : 1<p) (hq : 1<κ*p) (z : (Fin n→Plane)→Fin n→ℝ×ℝ),
        ContDiffOn ℝ 1 z U ∧
        (∀ξ∈U,ContDiffAt ℝ 1 z ξ ∧ matchingSystem p κ R G ξ (z ξ)=0 ∧
          ‖z ξ-leadingConfiguration κ R G ξ‖<1 ∧
          ∀y : Fin n→ℝ×ℝ,‖y-leadingConfiguration κ R G ξ‖≤1 →
            matchingSystem p κ R G ξ y=0 → y=z ξ) ∧
        ∀ξ∈K,∀v : Fin n→Plane,‖v‖≤1 →
        ∀RU RV : ℝ→Fin n→Plane→ℝ,
        (∀ᶠt in 𝓝 (0:ℝ),ActualProjectionSpec hΩ hb hgraph p κ hp hq
          (ξ+t • v) (z (ξ+t • v)) (RU t) (RV t)) →
        let W:=fun x=>configurationTransportVelocity ζ ξ v x
        let ru:=fun x j t=>RU t j (x+t • W x)
        let rv:=fun x j t=>RV t j (x+t • W x)
        (∀x∈Ω,∀j,HasDerivAt (ru x j) (deriv (ru x j) 0) 0) →
        (∀x∈Ω,∀j,HasDerivAt (rv x j) (deriv (rv x j) 0) 0) →
        (∀x∈Ω,∀j,|ru x j 0|+|rv x j 0|+|deriv (ru x j) 0|+|deriv (rv x j) 0|≤
          Cr*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) →
        let δ:=fun i=>Real.exp (-(p*concentrationRate κ+(z ξ i).1))
        let w:=residualWeight σ δ ξ
        let f:=fun x=>deriv (fun t=>projectedResidualU hΩ hb hgraph p κ hp hq
          (ξ+t • v) (z (ξ+t • v)) (RU t) (RV t) (x+t • W x)) 0
        let g:=fun x=>deriv (fun t=>projectedResidualV hΩ hb hgraph p κ hp hq
          (ξ+t • v) (z (ξ+t • v)) (RU t) (RV t) (x+t • W x)) 0
        BddAbove ((fun x=>|f x|/w x) '' Ω) ∧ BddAbove ((fun x=>|g x|/w x) '' Ω) ∧
          starGauge Ω w f+starGauge Ω w g≤C*(Real.exp (-(p*concentrationRate κ)))^η/p := by
  dsimp only
  have hsub : K⊆admissibleConfigurations n Ω := by
    intro ξ hξ
    refine ⟨fun i=>hinside ξ hξ i (mem_ball_self (by positivity)),?_⟩
    intro i j hij he
    exact Set.disjoint_left.mp (hsep ξ hξ i j hij) (mem_ball_self (by positivity))
      (he ▸ mem_ball_self (by positivity))
  have hR : ∀ξ∈K,∀i,ContDiffAt ℝ 1 (canonicalRobin hΩ hb hgraph) (ξ i) := by
    intro ξ hξ i
    exact ((canonicalRobin_contDiffOn_one hΩ hb hgraph) (ξ i) ((hsub hξ).1 i)).contDiffAt
      (hΩ.mem_nhds ((hsub hξ).1 i))
  have hopen : IsOpen {y : Plane×Plane | y.1∈Ω ∧ y.2∈Ω ∧ y.1≠y.2} :=
    (hΩ.preimage continuous_fst).inter ((hΩ.preimage continuous_snd).inter
      (isOpen_ne_fun continuous_fst continuous_snd))
  have hG : ∀ξ∈K,∀i j,i≠j → ContDiffAt ℝ 1 (canonicalGreen hΩ hb hgraph) (ξ i,ξ j) := by
    intro ξ hξ i j hij
    have hh:=And.intro ((hsub hξ).1 i) (And.intro ((hsub hξ).1 j) ((hsub hξ).2 i j hij))
    exact ((canonicalGreen_contDiffOn_one hΩ hb hgraph) (ξ i,ξ j) hh).contDiffAt (hopen.mem_nhds hh)
  obtain ⟨A,hA,hlead⟩:=leadingConfiguration_uniform_C1 (k₁:=k₁)
    (G:=fun x ξ=>canonicalGreen hΩ hb hgraph (x,ξ)) hk₀ hK hR hG

  obtain ⟨U0,P0,C0,hU0,hKU0,hU0c,hP0,_hC0,hcell⟩:=
    actual_canonical_cutoff_transport_bound hΩ hb hgraph hk₀ hk hK hsub hρ hsep hζabs hζone hζcut
  obtain ⟨Uc,Pc,Cc,hUc,hKUc,_hUcc,_hPc,hCc,hcore⟩:=
    actual_canonical_core_source_from_harmonic hΩ hb hgraph hJ hk₀ hk hm hσ hη hη1 hηm hCr
      hK hρ hinside hsep hζabs hζone hζcut
  obtain ⟨Uf,Pf,Cf,hUf,hKUf,_hUfc,_hPf,hCf,hfar⟩:=
    actual_canonical_far_source_transport hΩ hb hgraph hJ hk₀ hk hm hK hsub hρ hsep hζabs hζone hζcut
  obtain ⟨Ug,Pg,Cg,hUg,hKUg,_hUgc,_hPg,hCg,hglobal⟩:=
    actual_canonical_global_projection_from_harmonic hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hK hρ hinside hsep
      hζabs hζone hζcut
  let D:=Cg*(1+Cr)
  have hD : 0≤D := by dsimp [D]; positivity
  obtain ⟨Pe,_hPe,hext⟩:=uniform_actual_exterior_power_transport hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ
    (show 0≤A+1 by positivity) hD hη.le hK hinside
  let P:=max P0 (max Pc (max Pf (max Pg Pe)))
  refine ⟨U0∩(Uc∩(Uf∩Ug)),P,2*(Cc+n*Cf+D),hU0.inter (hUc.inter (hUf.inter hUg)),
    fun ξ hξ=>⟨hKU0 hξ,hKUc hξ,hKUf hξ,hKUg hξ⟩,
    (closure_mono inter_subset_left).trans hU0c,hP0.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ hpP hκ
  have hp0 : P0≤p:=(le_max_left _ _).trans hpP
  have hpc : Pc≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hpf : Pf≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))
  have hpg : Pg≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP)))
  have hpe : Pe≤p:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP)))
  obtain ⟨hp,hq,z,hzOn,hz,hcb⟩:=hcell p κ hp0 hκ
  obtain ⟨_hpc1,_hqc1,zc,_hzcOn,hzc,hcoreb⟩:=hcore p κ hpc hκ
  obtain ⟨_hpf1,_hqf1,zf,_hzfOn,hzf,hfarb⟩:=hfar p κ hpf hκ
  obtain ⟨_hpg1,_hqg1,zg,_hzgOn,hzg,hgb⟩:=hglobal p κ hpg hκ
  refine ⟨hp,hq,z,hzOn.mono inter_subset_left,fun ξ hξ=>hz ξ hξ.1,?_⟩
  intro ξ hξ v hv RU RV hspec hru hrv hrb
  let W:=fun x=>configurationTransportVelocity ζ ξ v x
  let path:=fun t : ℝ=>ξ+t • v
  let X:=fun (x : Plane) (t : ℝ)=>x+t • W x
  let ε:=Real.exp (-(p*concentrationRate κ))
  have hp0' : 0<p:=zero_lt_one.trans hp
  have hepos : 0<ε:=Real.exp_pos _
  have heone : ε≤1 := by
    apply Real.exp_le_one_iff.mpr
    have hr : 0≤concentrationRate κ := by
      unfold concentrationRate
      have hkpos:=hk₀.trans_le hκ.1
      positivity
    nlinarith
  have hep : ε^(m-2)≤1:=Real.rpow_le_one hepos.le heone (by linarith)
  have hpath : Tendsto path (𝓝 0) (𝓝 ξ) := by
    have hh : ContinuousAt path 0:=by dsimp [path]; fun_prop
    simpa only [path,zero_smul,add_zero] using hh.tendsto
  have hec : zc =ᶠ[𝓝 ξ] z:=canonical_matching_branches_eventuallyEq hU0 hUc
    (hKU0 hξ) (hKUc hξ) z zc (fun y hy=>(hz y hy).2.2.2)
    (fun y hy=>⟨(hzc y hy).2.2.1.le,(hzc y hy).2.1⟩)
  have hef : zf =ᶠ[𝓝 ξ] z:=canonical_matching_branches_eventuallyEq hU0 hUf
    (hKU0 hξ) (hKUf hξ) z zf (fun y hy=>(hz y hy).2.2.2)
    (fun y hy=>⟨(hzf y hy).2.2.1.le,(hzf y hy).2.1⟩)
  have heg : zg =ᶠ[𝓝 ξ] z:=canonical_matching_branches_eventuallyEq hU0 hUg
    (hKU0 hξ) (hKUg hξ) z zg (fun y hy=>(hz y hy).2.2.2)
    (fun y hy=>⟨(hzg y hy).2.2.1.le,(hzg y hy).2.1⟩)
  have hspecc : ∀ᶠt in 𝓝 (0:ℝ),ActualProjectionSpec hΩ hb hgraph p κ hp hq
      (path t) (zc (path t)) (RU t) (RV t) := by
    filter_upwards [hspec,hpath.eventually hec] with t hs he
    rw [he]
    exact hs
  let pu:=fun x t=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq (path t) (z (path t)) (RU t) j (X x t)
  let pv:=fun x t=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq (path t) (z (path t)) (RV t) j (X x t)
  have hproj (x : Plane) (hx : x∈Ω) : HasDerivAt (pu x) (deriv (pu x) 0) 0 ∧
      HasDerivAt (pv x) (deriv (pv x) 0) 0 ∧ |deriv (pu x) 0|+|deriv (pv x) 0|≤D/p := by
    have hrb' (j : Fin n) : |RU 0 j (X x 0)|+|RV 0 j (X x 0)|+
        |deriv (fun t=>RU t j (X x t)) 0|+|deriv (fun t=>RV t j (X x t)) 0|≤Cr/p := by
      exact (hrb x hx j).trans (div_le_div_of_nonneg_right
        (by nlinarith : Cr*ε^(m-2)≤Cr) hp0'.le)
    obtain ⟨hdu,hdv,hbnd⟩:=hgb ξ hξ v hv x hx RU RV Cr hCr (hru x hx) (hrv x hx) hrb'
    have heu:=matching_transport_germ (v:=v) heg
      (fun t y zz=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq y zz (RU t) j (X x t))
    have hev:=matching_transport_germ (v:=v) heg
      (fun t y zz=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq y zz (RV t) j (X x t))
    have hdu':=hdu.congr_of_eventuallyEq heu.symm
    have hdv':=hdv.congr_of_eventuallyEq hev.symm
    rw [heu.deriv_eq] at hdu'
    rw [hev.deriv_eq] at hdv'
    rw [heu.deriv_eq,hev.deriv_eq] at hbnd
    exact ⟨hdu',hdv',hbnd⟩
  have hcore' (x : Plane) (_hx : x∈Ω) (i : Fin n) (hi : x∈ball (path 0 i) (3*ρ)) :
      (|deriv (fun t=>(pv x t)^p-(max (matchedCellV p κ hp hq (path t) (z (path t)) i (X x t)) 0)^p) 0|+
       |deriv (fun t=>(pu x t)^(κ*p)-(max (matchedCellU p κ hp hq (path t) (z (path t)) i (X x t)) 0)^(κ*p)) 0|)/
       scaledBubbleWeight σ (Real.exp (-(p*concentrationRate κ+(z ξ i).1))) (path 0 i) x≤Cc*ε^η/p := by
    have hi' : x∈ball (ξ i) (3*ρ):=by simpa [path] using hi
    have hxΩ : x∈Ω:=hinside ξ hξ i ((ball_subset_ball (by linarith)) hi')
    have hh:=hcoreb ξ hξ v hv i x hi' RU RV hspecc (hru x hxΩ) (hrv x hxΩ) (hrb x hxΩ)
    have hev:=matching_transport_germ (v:=v) hec
      (fun t y zz=>(∑j,matchedProjectionV hΩ hb hgraph p κ hp hq y zz (RV t) j (X x t))^p-
        (max (matchedCellV p κ hp hq y zz i (X x t)) 0)^p)
    have heu:=matching_transport_germ (v:=v) hec
      (fun t y zz=>(∑j,matchedProjectionU hΩ hb hgraph p κ hp hq y zz (RU t) j (X x t))^(κ*p)-
        (max (matchedCellU p κ hp hq y zz i (X x t)) 0)^(κ*p))
    rw [hev.deriv_eq,heu.deriv_eq,hec.eq_of_nhds] at hh
    simpa only [path,zero_smul,add_zero] using hh
  have hfar' (x : Plane) (hx : x∈Ω) (i : Fin n) (hi : ρ≤‖x-path 0 i‖) :
      |deriv (fun t=>(max (matchedCellV p κ hp hq (path t) (z (path t)) i (X x t)) 0)^p) 0|+
      |deriv (fun t=>(max (matchedCellU p κ hp hq (path t) (z (path t)) i (X x t)) 0)^(κ*p)) 0|≤Cf*ε^(m-2)/p := by
    have hh:=hfarb ξ hξ v hv x hx i (by simpa [path] using hi)
    dsimp only at hh
    have hev:=matching_transport_germ (v:=v) hef
      (fun t y zz=>(max (matchedCellV p κ hp hq y zz i (X x t)) 0)^p)
    have heu:=matching_transport_germ (v:=v) hef
      (fun t y zz=>(max (matchedCellU p κ hp hq y zz i (X x t)) 0)^(κ*p))
    rw [hev.deriv_eq,heu.deriv_eq] at hh
    exact hh
  have hznorm : ‖z ξ‖≤A+1 := by
    have hh:=norm_add_le (z ξ-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
      (fun a b=>canonicalGreen hΩ hb hgraph (a,b)) ξ)
      (leadingConfiguration κ (canonicalRobin hΩ hb hgraph) (fun a b=>canonicalGreen hΩ hb hgraph (a,b)) ξ)
    simp only [sub_add_cancel] at hh
    linarith [(hz ξ (hKU0 hξ)).2.2.1,(hlead κ hκ ξ hξ).1]
  have hext' (x : Plane) (hx : x∈Ω) (hi : ∀i,ρ≤‖x-path 0 i‖) :
      |deriv (fun t=>(pv x t)^p) 0|+|deriv (fun t=>(pu x t)^(κ*p)) 0|≤D*ε^η/p := by
    have hs0:=hspec.self_of_nhds
    have hcoord (i : Fin n) : |(z ξ i).1|≤A+1 ∧ |(z ξ i).2|≤A+1 :=
      ⟨(norm_fst_le _).trans ((norm_le_pi_norm (z ξ) i).trans hznorm),
       (norm_snd_le _).trans ((norm_le_pi_norm (z ξ) i).trans hznorm)⟩
    exact hext p κ hpe hκ hp hq path (fun t=>z (path t)) RU RV (X x)
      (by simpa [path] using hξ) (by simpa [X] using subset_closure hx)
      (by simpa [X] using hi) (by simpa [path] using hcoord) hs0
      (hproj x hx).1 (hproj x hx).2.1 (hproj x hx).2.2
  have hnear (x : Plane) (hx : x∈Ω) : ∀ᶠt in 𝓝 (0:ℝ),X x t∈Ω ∧
      ActualProjectionSpec hΩ hb hgraph p κ hp hq (path t) (z (path t)) (RU t) (RV t) := by
    have hh : Tendsto (X x) (𝓝 0) (𝓝 x) := by
      have hc : ContinuousAt (X x) 0:=by dsimp [X]; fun_prop
      simpa only [X,zero_smul,add_zero] using hc.tendsto
    exact (hh.eventually (hΩ.mem_nhds hx)).and hspec
  have hh:=actual_transported_residual_star_from_estimates hΩ hb hgraph hp hq hρ hepos heone
    (show η ≤ m - 2 by linarith) hCc.le hCf.le hD path (fun t=>z (path t)) RU RV X
    (fun i=>Real.exp (-(p*concentrationRate κ+(z ξ i).1))) (fun _=>Real.exp_pos _)
    (by simpa [path] using hsep ξ hξ) hnear
    (fun x hx i=>((hcb ξ hξ i).2 v hv x hx).2.2.1.differentiableAt)
    (fun x hx i=>((hcb ξ hξ i).2 v hv x hx).2.2.2.1.differentiableAt)
    (fun x hx=>(hproj x hx).1.differentiableAt) (fun x hx=>(hproj x hx).2.1.differentiableAt)
    hcore' hfar' hext'
  simpa only [path,zero_smul,add_zero] using hh

end PlanarArxiv.Construction
