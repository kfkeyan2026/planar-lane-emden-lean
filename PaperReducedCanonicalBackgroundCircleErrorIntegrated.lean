import ReducedCanonicalBackgroundCircleErrorIntegrated
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedCanonicalProjectionCircleJet
import PaperReducedCanonicalCoefficientMovingJet
import PaperReducedCanonicalCircleMovingPairIntegrated
import ReducedMovingScalarGradientPair
import ReducedC1FiniteWeightedPairAssembly
import LinearActualBranchMultiplier

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter Metric InnerProductSpace RadialShooting
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectionCell LinearInverse ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The literal normalized background value/gradient pairs have the
canonical moving-circle first-jet error, for the given actual branch and
the same harmonic remainders. All coefficient and tail estimates are internal. -/
theorem uniform_canonical_background_circle_pair_error {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hm:2 < m) (hρ:0<ρ)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀j,ball (ξ j) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃P C:ℝ,1<P ∧ 0<C ∧ ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→∀hp:1<p,∀hq:1<κ*p,
    ∀z:(Fin N→E)→Fin N→ℝ×ℝ,∀ξ∈K,DifferentiableAt ℝ z ξ→
    (∀ᶠβ in 𝓝 ξ,‖z β-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
      (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β‖≤1 ∧
      matchingSystem p κ (canonicalRobin hΩ hb hgraph)
        (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β (z β)=0)→
    ∀v:Fin N→E,‖v‖≤1→∀RU RV:ℝ→Fin N→E→ℝ,
    (∀ᶠt in 𝓝 (0:ℝ),ActualProjectionSpec hΩ hb hgraph p κ hp hq
      (ξ+t • v) (z (ξ+t • v)) (RU t) (RV t))→
    (∀j,∀ᶠt in 𝓝 (0:ℝ),ContinuousOn (RU t j) (closure Ω) ∧ ContinuousOn (RV t j) (closure Ω) ∧
      HarmonicOnNhd (RU t j) Ω ∧ HarmonicOnNhd (RV t j) Ω ∧
      EqOn (RU t j) (physicalRemainderU (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
        (z (ξ+t • v) j).1 ((ξ+t • v) j)) (frontier Ω) ∧
      EqOn (RV t j) (physicalRemainderV (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
        (z (ξ+t • v) j).1 ((ξ+t • v) j)) (frontier Ω))→
    ∀i:Fin N,∀θ:ℝ,
    let X:=fun t:ℝ=>ξ i+(3*ρ) • circleNormal θ+t • (v i)
    let FU:=fun j t=>movingScalarGradientPair
      (fun t=>matchedProjectionU hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v)) (RU t) j) X t
    let FV:=fun j t=>movingScalarGradientPair
      (fun t=>matchedProjectionV hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v)) (RV t) j) X t
    let G:=fun j t=>canonicalIndividualCirclePair hΩ hb hgraph ρ i j (ξ+t • v) θ
    let HU:=fun t:ℝ=>p • (∑j,FU j t)-canonicalOuterCoefficientU κ • (∑j,G j t)
    let HV:=fun t:ℝ=>p • (∑j,FV j t)-canonicalOuterCoefficientV κ • (∑j,G j t)
    HasDerivAt HU (deriv HU 0) 0 ∧ HasDerivAt HV (deriv HV 0) 0 ∧
      (‖HU 0‖+‖deriv HU 0‖)+(‖HV 0‖+‖deriv HV 0‖)≤
        C*((1+Real.log p)/p+(Real.exp (-(p*concentrationRate κ)))^(m-2)) := by
  let :CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨P₁,Cr,hP₁,hCr,hrem⟩:=uniform_canonical_projection_circle_moving_jet hΩ hb hgraph hJ hk₀ hk hm hρ hK hsub hinside hsep
  obtain ⟨P₂,Cc,_hP₂,hCc,hcoeff⟩:=uniform_canonical_coefficient_moving_jet hΩ hb hgraph hJ hk₀ hk hK hsub
  obtain ⟨M,hM,hgreen⟩:=canonicalIndividualCirclePair_uniform_moving_jets hΩ hb hgraph hholder hα₀ hα₀1 hρ hK hinside hsep
  refine ⟨max P₁ P₂,2*(N+1)*(Cr+M*Cc),hP₁.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ hpP hκ hp hq z ξ hξ hz hnear v hv RU RV hspec htrace i θ X FU FV G HU HV
  let path:=fun t:ℝ=>ξ+t • v
  let PU:=fun j t=>matchedProjectionU hΩ hb hgraph p κ hp hq (path t) (z (path t)) (RU t) j
  let PV:=fun j t=>matchedProjectionV hΩ hb hgraph p κ hp hq (path t) (z (path t)) (RV t) j
  let Kgreen:=fun j t y=>canonicalGreen hΩ hb hgraph (y,path t j)
  let AU:=fun j t=>2*Real.pi*amplitudeU p (κ*p) (p*concentrationRate κ+(z (path t) j).1)*
    massA (matchedProfile p κ (z (path t) j).2 hp hq)/(κ*p)
  let AV:=fun j t=>2*Real.pi*amplitudeV p (κ*p) (p*concentrationRate κ+(z (path t) j).1)*
    massB (matchedProfile p κ (z (path t) j).2 hp hq)/p
  let EU:=fun j t y=>PU j t y-AU j t*Kgreen j t y
  let EV:=fun j t y=>PV j t y-AV j t*Kgreen j t y
  let eU:=fun j=>movingScalarGradientPair (EU j) X
  let eV:=fun j=>movingScalarGradientPair (EV j) X
  let cU:=fun j t=>p*AU j t
  let cV:=fun j t=>p*AV j t
  let eps:=(Real.exp (-(p*concentrationRate κ)))^(m-2)
  let rate:=(1+Real.log p)/p
  have hp0:0<p:=zero_lt_one.trans hp
  have heps:0≤eps:=Real.rpow_nonneg (Real.exp_pos _).le _
  have hrate:0≤rate:=div_nonneg (by linarith [Real.log_nonneg hp.le]) hp0.le
  have hg (j:Fin N):HasDerivAt (G j) (deriv (G j) 0) 0 ∧ ‖G j 0‖+‖deriv (G j) 0‖≤M:=
    hgreen ξ hξ i j θ v hv
  have hc j:=hcoeff p κ ((le_max_right _ _).trans hpP) hκ hp hq z ξ hξ hz hnear v hv j
  have hcU j:HasDerivAt (cU j) (deriv (cU j) 0) 0:=(hc j).1
  have hcV j:HasDerivAt (cV j) (deriv (cV j) 0) 0:=(hc j).2.1
  have hcUb j:|cU j 0-canonicalOuterCoefficientU κ|+|deriv (cU j) 0|≤Cc*rate:=by
    have hh:|cU j 0-canonicalOuterCoefficientU κ|+|deriv (cU j) 0|+
      |cV j 0-canonicalOuterCoefficientV κ|+|deriv (cV j) 0|≤Cc*rate:=by
      simpa only [rate,cU,cV,AU,AV,path,mul_div_assoc] using (hc j).2.2
    linarith [abs_nonneg (cV j 0-canonicalOuterCoefficientV κ),abs_nonneg (deriv (cV j) 0)]
  have hcVb j:|cV j 0-canonicalOuterCoefficientV κ|+|deriv (cV j) 0|≤Cc*rate:=by
    have hh:|cU j 0-canonicalOuterCoefficientU κ|+|deriv (cU j) 0|+
      |cV j 0-canonicalOuterCoefficientV κ|+|deriv (cV j) 0|≤Cc*rate:=by
      simpa only [rate,cU,cV,AU,AV,path,mul_div_assoc] using (hc j).2.2
    linarith [abs_nonneg (cU j 0-canonicalOuterCoefficientU κ),abs_nonneg (deriv (cU j) 0)]
  have he j:HasDerivAt (eU j) (deriv (eU j) 0) 0 ∧
      HasDerivAt (eV j) (deriv (eV j) 0) 0 ∧
      ‖eU j 0‖+‖deriv (eU j) 0‖≤Cr*eps/p ∧ ‖eV j 0‖+‖deriv (eV j) 0‖≤Cr*eps/p:=by
    have hr:=hrem p κ ((le_max_left _ _).trans hpP) hκ hp hq z ξ hξ hz hnear v hv RU RV htrace i j θ
    change HasDerivAt (fun t=>EU j t (X t)) _ 0 ∧ HasDerivAt (fun t=>EV j t (X t)) _ 0 ∧
      HasDerivAt (fun t=>fderiv ℝ (EU j t) (X t)) _ 0 ∧ HasDerivAt (fun t=>fderiv ℝ (EV j t) (X t)) _ 0 ∧ _ at hr
    have hdu:=movingScalarGradientPair_hasDerivAt (EU j) X _ _ hr.1 hr.2.2.1
    have hdv:=movingScalarGradientPair_hasDerivAt (EV j) X _ _ hr.2.1 hr.2.2.2.1
    have hbu:=movingScalarGradientPair_norm_add_deriv_le (EU j) X hr.1 hr.2.2.1
    have hbv:=movingScalarGradientPair_norm_add_deriv_le (EV j) X hr.2.1 hr.2.2.2.1
    have hsum: (‖eU j 0‖+‖deriv (eU j) 0‖)+(‖eV j 0‖+‖deriv (eV j) 0‖)≤Cr*eps/p:=by
      exact (add_le_add hbu hbv).trans (by
        simpa only [EU,EV,PU,PV,AU,AV,Kgreen,X,path,eps,add_assoc] using hr.2.2.2.2)
    exact ⟨hdu.differentiableAt.hasDerivAt,hdv.differentiableAt.hasDerivAt,
      by linarith [norm_nonneg (eV j 0),norm_nonneg (deriv (eV j) 0)],
      by linarith [norm_nonneg (eU j 0),norm_nonneg (deriv (eU j) 0)]⟩
  have hXeq t:X t=path t i+(3*ρ) • circleNormal θ:=by
    dsimp [X,path]
    module
  have hGval j t:G j t=(Kgreen j t (X t),DeGiorgi.smoothGradField (Kgreen j t) (X t)):=by
    rw [hXeq]
    rfl
  have hspace:∀ᶠt in 𝓝 (0:ℝ),X t∈Ω ∧ ∀j,path t j∈Ω ∧ X t≠path t j:=by
    have hXc:ContinuousAt X 0:=continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hx0:X 0∈ball (ξ i) (4*ρ):=by
      simp only [X,zero_smul,add_zero,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
        Real.norm_eq_abs,circleNormal_norm,mul_one,abs_of_pos (by positivity : 0<3*ρ)]
      linarith
    have hjnear:∀j,∀ᶠt in 𝓝 (0:ℝ),path t j∈Ω ∧ X t≠path t j:=by
      intro j
      have hpj:ContinuousAt (fun t=>path t j) 0:=
        (continuous_apply j).continuousAt.comp (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
      have hne:X 0≠path 0 j:=by
        simp only [path,zero_smul,add_zero]
        by_cases hij:i=j
        · subst j
          intro hh
          have hn:=congrArg (fun y:E=>‖y-ξ i‖) hh
          simp only [X,zero_smul,add_zero,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
            circleNormal_norm,mul_one,abs_of_pos (by positivity : 0<3*ρ),sub_self,norm_zero] at hn
          linarith
        · intro hh
          exact Set.disjoint_left.mp (hsep ξ hξ i j hij) hx0 (hh.symm ▸ mem_ball_self (by positivity))
      exact (hpj.eventually (by simpa [path] using hΩ.mem_nhds ((hsub hξ).1 j))).and
        ((hXc.prodMk hpj).eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne))
    exact (hXc.eventually (hΩ.mem_nhds (hinside ξ hξ i hx0))).and (Filter.eventually_all.mpr hjnear)
  have hident:∀ᶠt in 𝓝 (0:ℝ),∀j,
      FU j t=eU j t+(cU j t/p) • G j t ∧ FV j t=eV j t+(cV j t/p) • G j t:=by
    filter_upwards [hspec,hspace] with t ht hsp
    intro j
    have hopen:IsOpen {w:E×E|w.1∈Ω ∧ w.2∈Ω ∧ w.1≠w.2}:=
      (hΩ.preimage continuous_fst).inter ((hΩ.preimage continuous_snd).inter
        (isOpen_ne_fun continuous_fst continuous_snd))
    have hgD:DifferentiableAt ℝ (Kgreen j t) (X t):=by
      have hJ:DifferentiableAt ℝ (fun y:E=>(y,path t j)) (X t):=
        differentiableAt_id.prodMk (differentiableAt_const (path t j))
      have hKG:ContDiffAt ℝ 1 (canonicalGreen hΩ hb hgraph) (X t,path t j):=
        (canonicalGreen_contDiffOn_one hΩ hb hgraph).contDiffAt
          (hopen.mem_nhds ⟨hsp.1,(hsp.2 j).1,(hsp.2 j).2⟩)
      exact (hKG.differentiableAt (by norm_num)).comp (X t) hJ
    have hpu:DifferentiableAt ℝ (PU j t) (X t):=((ht j).2.2.1.contDiffAt
      (mem_of_superset (hΩ.mem_nhds hsp.1) subset_closure)).differentiableAt (by norm_num)
    have hpv:DifferentiableAt ℝ (PV j t) (X t):=((ht j).2.2.2.1.contDiffAt
      (mem_of_superset (hΩ.mem_nhds hsp.1) subset_closure)).differentiableAt (by norm_num)
    have heU:cU j t/p=AU j t:=by dsimp [cU]; field_simp
    have heV:cV j t/p=AV j t:=by dsimp [cV]; field_simp
    rw [heU,heV,hGval]
    exact ⟨scalar_gradient_pair_sub_identity (PU j t) (Kgreen j t) (X t) (AU j t) hpu hgD,
      scalar_gradient_pair_sub_identity (PV j t) (Kgreen j t) (X t) (AV j t) hpv hgD⟩
  have hh:=finite_normalized_pair_jet_error FU FV G eU eV cU cV
    (fun j=>deriv (cU j) 0) (fun j=>deriv (cV j) 0) (fun j=>deriv (G j) 0)
    (fun j=>deriv (eU j) 0) (fun j=>deriv (eV j) 0) hcU hcV (fun j=>(hg j).1)
    (fun j=>(he j).1) (fun j=>(he j).2.1) hp0 (by positivity) (mul_nonneg hCc.le hrate) hM.le
    (hident.mono (fun _ ht j=>(ht j).1)) (hident.mono (fun _ ht j=>(ht j).2))
    (fun j=>(he j).2.2.1) (fun j=>(he j).2.2.2) hcUb hcVb (fun j=>(hg j).2)
  refine ⟨hh.1.differentiableAt.hasDerivAt,hh.2.1.differentiableAt.hasDerivAt,?_⟩
  have hb':(‖HU 0‖+‖deriv HU 0‖)+(‖HV 0‖+‖deriv HV 0‖)≤
      2*N*(Cr*eps+M*Cc*rate):=by
    convert hh.2.2.2.1 using 1; simp only [Fintype.card_fin]
    field_simp
  have hmix:Cr*eps+M*Cc*rate≤(Cr+M*Cc)*(rate+eps):=by
    nlinarith [mul_nonneg hCr.le hrate,mul_nonneg (mul_nonneg hM.le hCc.le) heps]
  calc
    _ ≤ 2*N*(Cr*eps+M*Cc*rate) := hb'
    _ ≤ 2*N*((Cr+M*Cc)*(rate+eps)) := mul_le_mul_of_nonneg_left hmix (by positivity)
    _ ≤ 2*(N+1)*((Cr+M*Cc)*(rate+eps)) :=
      mul_le_mul_of_nonneg_right (by nlinarith : 2*(N:ℝ)≤2*(N+1))
        (mul_nonneg (show 0≤Cr+M*Cc by positivity) (add_nonneg hrate heps))
    _ = _ := by dsimp only [rate,eps]; ring

end PlanarArxiv.Construction
