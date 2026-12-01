import PaperTransportActualCorePairSource
import PaperTransportCanonicalCutoffBound
import PaperTransportCanonicalErrorBound
import PaperTransportCanonicalPhysicalTail
import PaperTransportActualLocalRemainder
import TransportMatchingBranchGerm
import GeometricUniformRemainder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Metric Filter RadialShooting
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Geometric MatchingGreen ProjectionCell LinearInverse Residual
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Genuine weighted core source transport on the original canonical
branch, with only the same harmonic-remainder transport estimate left as an
explicit upstream datum. No geometric or normalized error bound is assumed. -/
theorem actual_canonical_core_source_from_harmonic {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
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
        ∀ξ∈K,∀v : Fin n→Plane,‖v‖≤1 → ∀i : Fin n,∀x∈ball (ξ i) (3*ρ),
        ∀RU RV : ℝ→Fin n→Plane→ℝ,
        (∀ᶠt in 𝓝 (0:ℝ),ActualProjectionSpec hΩ hb hgraph p κ hp hq
          (ξ+t • v) (z (ξ+t • v)) (RU t) (RV t)) →
        let W:=configurationTransportVelocity ζ ξ v x
        let ru:=fun j t=>RU t j (x+t • W)
        let rv:=fun j t=>RV t j (x+t • W)
        (∀j,HasDerivAt (ru j) (deriv (ru j) 0) 0) →
        (∀j,HasDerivAt (rv j) (deriv (rv j) 0) 0) →
        (∀j,|ru j 0|+|rv j 0|+|deriv (ru j) 0|+|deriv (rv j) 0|≤
          Cr*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) →
        (|deriv (fun t=>(∑j,matchedProjectionV hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v)) (RV t) j (x+t • W))^p-
          (max (matchedCellV p κ hp hq (ξ+t • v) (z (ξ+t • v)) i (x+t • W)) 0)^p) 0|+
         |deriv (fun t=>(∑j,matchedProjectionU hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v)) (RU t) j (x+t • W))^(κ*p)-
          (max (matchedCellU p κ hp hq (ξ+t • v) (z (ξ+t • v)) i (x+t • W)) 0)^(κ*p)) 0|)/
          scaledBubbleWeight σ (Real.exp (-(p*concentrationRate κ+(z ξ i).1))) (ξ i) x ≤
          C*(Real.exp (-(p*concentrationRate κ)))^η/p := by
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
  obtain ⟨Uc,Pc,Cc,hUc,hKUc,hUcc,hPc,hCc,hcell⟩:=
    actual_canonical_cutoff_transport_bound hΩ hb hgraph hk₀ hk hK hsub hρ hsep hζabs hζone hζcut
  obtain ⟨Ue,Pe,Ce,hUe,hKUe,_hUec,_hPe,hCe,herror⟩:=
    actual_canonical_geometric_transport_bound hΩ hb hgraph hk₀ hk hK hρ hinside hsep
  obtain ⟨Ut,Pt,Ct,hUt,hKUt,_hUtc,_hPt,hCt,htail⟩:=
    actual_canonical_physical_tail_transport_bound (B:=(n:ℝ)) hΩ hb hgraph hJ hk₀ hk hm hρ (by positivity) hK hsub
  obtain ⟨Ps,_hPs,hshift⟩:=hJ.uniform_shift hk₀ hk (show 0≤A+1 by positivity)
  let Crem:=Cr+n*(Ct+Cr)
  have hCrem : 0≤Crem := by dsimp [Crem]; positivity
  obtain ⟨Pf,Cf,_hPf,hCf,hsource⟩:=uniform_actual_core_pair_source_transport hΩ hb hgraph hJ hk₀ hk hm
    hσ hη hη1 hηm (show 0≤3*ρ by positivity) (show 0≤A+1 by positivity) hCe.le hCrem hCc.le
  let P:=max Pc (max Pe (max Pt (max Ps Pf)))
  refine ⟨Uc∩(Ue∩Ut),P,Cf,hUc.inter (hUe.inter hUt),
    fun ξ hξ=>⟨hKUc hξ,hKUe hξ,hKUt hξ⟩,
    (closure_mono inter_subset_left).trans hUcc,hPc.trans_le (le_max_left _ _),hCf,?_⟩
  intro p κ hpP hκ
  have hpc : Pc≤p:=(le_max_left _ _).trans hpP
  have hpe : Pe≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hpt : Pt≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))
  have hps : Ps≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP)))
  have hpf : Pf≤p:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP)))
  obtain ⟨hp,hq,z,hzOn,hz,hcb⟩:=hcell p κ hpc hκ
  obtain ⟨_hpe1,_hqe1,ze,_hzeOn,hze,heb⟩:=herror p κ hpe hκ
  obtain ⟨_hpt1,_hqt1,zt,_hztOn,hzt,htb⟩:=htail p κ hpt hκ
  refine ⟨hp,hq,z,hzOn.mono inter_subset_left,fun ξ hξ=>hz ξ hξ.1,?_⟩
  intro ξ hξ v hv i x hx RU RV hspec hru hrv hrb
  have hxnorm : ‖x-ξ i‖<3*ρ := by simpa only [mem_ball,dist_eq_norm] using hx
  have hW : configurationTransportVelocity ζ ξ v x=v i:=
    configurationTransportVelocity_on_core hρ (hsep ξ hξ) hζone hζcut v i hxnorm
  rw [hW] at hru hrv hrb ⊢
  let path:=fun t : ℝ=>ξ+t • v
  let X:=fun t : ℝ=>x+t • v i
  have hpath : HasDerivAt path v 0 := by
    simpa only [path, id_eq, one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add ξ
  have htpath : Tendsto path (𝓝 0) (𝓝 ξ) := by simpa only [path,zero_smul,add_zero] using hpath.continuousAt.tendsto
  have hXpath : Continuous X := by dsimp [X]; fun_prop
  have hxΩ : x∈Ω:=hinside ξ hξ i ((ball_subset_ball (by linarith)) hx)
  have hnear : ∀ᶠt in 𝓝 (0:ℝ),X t∈closure Ω ∧
      matchingSystem p κ (canonicalRobin hΩ hb hgraph) (fun a b=>canonicalGreen hΩ hb hgraph (a,b))
        (path t) (z (path t))=0 ∧ ActualProjectionSpec hΩ hb hgraph p κ hp hq
          (path t) (z (path t)) (RU t) (RV t) := by
    have hX0 : Tendsto X (𝓝 0) (𝓝 x) := by
      have hh : ContinuousAt X 0:=hXpath.continuousAt
      simpa only [X,zero_smul,add_zero] using hh.tendsto
    filter_upwards [hX0.eventually (hΩ.mem_nhds hxΩ),htpath.eventually (hUc.mem_nhds (hKUc hξ)),hspec]
      with t hx' ht' hs'
    exact ⟨subset_closure hx',(hz _ ht').2.1,hs'⟩
  have he : ze =ᶠ[𝓝 ξ] z:=canonical_matching_branches_eventuallyEq hUc hUe
    (hKUc hξ) (hKUe hξ) z ze (fun η hη=>(hz η hη).2.2.2)
    (fun η hη=>⟨(hze η hη).2.2.1.le,(hze η hη).2.1⟩)
  have heu:=matching_transport_germ (v:=v) he (fun t η zz=>actualErrorU hΩ hb hgraph p κ η zz i (X t))
  have hev:=matching_transport_germ (v:=v) he (fun t η zz=>actualErrorV hΩ hb hgraph p κ η zz i (X t))
  obtain ⟨hedu,hedv,he0,he1⟩:=heb ξ hξ v hv i x hx
  have hdu:=hedu.congr_of_eventuallyEq heu.symm
  have hdv:=hedv.congr_of_eventuallyEq hev.symm
  rw [heu.deriv_eq] at hdu
  rw [hev.deriv_eq] at hdv
  rw [heu.deriv_eq,hev.deriv_eq] at he1
  simp only [zero_smul,add_zero] at he0
  rw [he.eq_of_nhds] at he0
  have het : zt =ᶠ[𝓝 ξ] z:=canonical_matching_branches_eventuallyEq hUc hUt
    (hKUc hξ) (hKUt hξ) z zt (fun η hη=>(hz η hη).2.2.2)
    (fun η hη=>⟨(hzt η hη).2.2.1.le,(hzt η hη).2.1⟩)
  let tu:=fun j t=>physicalRemainderU (matchedProfile p κ (z (path t) j).2 hp hq)
    (z (path t) j).1 (path t j) (X t)
  let tv:=fun j t=>physicalRemainderV (matchedProfile p κ (z (path t) j).2 hp hq)
    (z (path t) j).1 (path t j) (X t)
  have hfar:=(separated_local_ball hρ ξ (hinside ξ hξ) (hsep ξ hξ) i hx).2
  have htails (j : Fin n) (hj : j∈Finset.univ.erase i) :
      HasDerivAt (tu j) (deriv (tu j) 0) 0 ∧ HasDerivAt (tv j) (deriv (tv j) 0) 0 ∧
      |tu j 0|+|tv j 0|+|deriv (tu j) 0|+|deriv (tv j) 0|≤Ct*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
    obtain ⟨htu,htv,hbnd⟩:=htb ξ hξ j v hv x (configurationTransportVelocity ζ ξ v x)
      (hfar j hj) (configurationTransportVelocity_norm_le hζabs ξ v hv x)
    rw [hW] at htu htv hbnd
    have htuEq:=matching_transport_germ (v:=v) het
      (fun t η zz=>physicalRemainderU (matchedProfile p κ (zz j).2 hp hq) (zz j).1 (η j) (X t))
    have htvEq:=matching_transport_germ (v:=v) het
      (fun t η zz=>physicalRemainderV (matchedProfile p κ (zz j).2 hp hq) (zz j).1 (η j) (X t))
    have htu':=htu.congr_of_eventuallyEq htuEq.symm
    have htv':=htv.congr_of_eventuallyEq htvEq.symm
    rw [htuEq.deriv_eq] at htu'
    rw [htvEq.deriv_eq] at htv'
    refine ⟨htu',htv',?_⟩
    have hu0:=congrArg abs htuEq.eq_of_nhds
    have hv0:=congrArg abs htvEq.eq_of_nhds
    have hud:=congrArg abs htuEq.deriv_eq
    have hvd:=congrArg abs htvEq.deriv_eq
    linarith [hbnd,hu0,hv0,hud,hvd]
  have hother : ∀ᶠt in 𝓝 (0:ℝ),∀j∈Finset.univ.erase i,path t j∈Ω ∧ X t≠path t j := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hj : j∈Finset.univ.erase i
    · have hi : ∀ᶠt in 𝓝 (0:ℝ),path t j∈Ω := by
        have hh : Tendsto (fun t=>path t j) (𝓝 0) (𝓝 (ξ j)):=
          (continuous_apply j).continuousAt.tendsto.comp htpath
        exact hh.eventually (hΩ.mem_nhds ((hsub hξ).1 j))
      have hn : x≠ξ j := by intro hh; have hf:=hfar j hj; simp only [hh,sub_self,norm_zero] at hf; linarith
      have hh : ContinuousAt (fun t=>X t-path t j) 0 := by dsimp [X,path]; fun_prop
      have ht : Tendsto (fun t=>X t-path t j) (𝓝 0) (𝓝 (x-ξ j)) := by
        simpa only [X,path,zero_smul,add_zero] using hh.tendsto
      filter_upwards [hi,ht.eventually (isOpen_compl_singleton.mem_nhds (show x-ξ j≠0 from sub_ne_zero.mpr hn))]
        with t hi' hn'
      exact fun _=>⟨hi',sub_ne_zero.mp hn'⟩
    · exact Filter.Eventually.of_forall (fun _ hj'=> (hj hj').elim)
  have hloc:=local_remainder_transport_from_tail_and_harmonic hΩ hb hgraph p κ hp hq path
    (fun t=>z (path t)) RU RV X i 0 hCr hCt.le
    (show 0≤(Real.exp (-(p*concentrationRate κ)))^(m-2)/p by positivity) hother
    (fun j=>(hru j).differentiableAt) (fun j=>(hrv j).differentiableAt)
    (fun j hj=>(htails j hj).1.differentiableAt) (fun j hj=>(htails j hj).2.1.differentiableAt)
    (fun j=>by simpa only [mul_div_assoc] using hrb j)
    (fun j hj=>by simpa only [mul_div_assoc] using (htails j hj).2.2)
  let L:=physicalMatchingL p κ z i
  let Q : (Fin n→ℝ×ℝ)→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj i)
  have hLD : DifferentiableAt ℝ L ξ:=(Q.differentiableAt.comp ξ
    ((hz ξ (hKUc hξ)).1.differentiableAt (by norm_num))).const_add (p*concentrationRate κ)
  have hLcurve:=hLD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp [path] : ξ=path 0)
  have hLbound:=(hcb ξ hξ i).1
  have hDL : |fderiv ℝ L ξ v|≤Cc := by
    calc
      _≤‖fderiv ℝ L ξ‖*‖v‖:=(fderiv ℝ L ξ).le_opNorm v
      _≤‖fderiv ℝ L ξ‖:=mul_le_of_le_one_right (norm_nonneg _) hv
      _≤Cc:=by dsimp only [L]; nlinarith [sq_nonneg p,norm_nonneg (fderiv ℝ (physicalMatchingS p κ z i) ξ)]
  have hznorm : ‖z ξ‖≤A+1 := by
    have hh:=norm_add_le (z ξ-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
      (fun a b=>canonicalGreen hΩ hb hgraph (a,b)) ξ)
      (leadingConfiguration κ (canonicalRobin hΩ hb hgraph) (fun a b=>canonicalGreen hΩ hb hgraph (a,b)) ξ)
    simp only [sub_add_cancel] at hh
    linarith [(hz ξ (hKUc hξ)).2.2.1,(hlead κ hκ ξ hξ).1]
  have hell : |(z ξ i).1|≤A+1:=(norm_fst_le _).trans ((norm_le_pi_norm (z ξ) i).trans hznorm)
  have hs:=hshift p κ (z ξ i).2 hps hκ
    ((norm_snd_le _).trans ((norm_le_pi_norm (z ξ) i).trans hznorm))
  obtain ⟨hprof,hprofbd,_hcu,_hcv,_hcbd⟩:=(hcb ξ hξ i).2 v hv x hxΩ
  rw [hW] at hprof hprofbd
  have hh:=hsource p κ hpf hκ hp hq path (fun t=>z (path t)) RU RV X i 0 _ _
    (by simpa [path] using hell) (by simpa [path] using hs) (by simpa [path,X] using hxnorm.le)
    hnear hLcurve hprof hDL hprofbd hdu.differentiableAt hdv.differentiableAt
    hloc.1.differentiableAt hloc.2.1.differentiableAt
    (by simpa only [path,X,zero_smul,add_zero] using he0)
    (by simpa only [path,X,zero_smul,add_zero] using he1)
    (by simpa only [Crem,mul_div_assoc] using hloc.2.2.1)
    (by simpa only [Crem,mul_div_assoc] using hloc.2.2.2)
  simpa only [path,X,zero_smul,add_zero] using hh

end PlanarArxiv.Construction
