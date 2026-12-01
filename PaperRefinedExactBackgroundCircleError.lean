import RefinedExactBackgroundCircleError
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedCanonicalProjectionCircleJet
import RefinedExactCoefficientRatios
import PaperReducedCanonicalCircleMovingPairIntegrated
import ReducedMovingScalarGradientPair
import RefinedFiniteWeightedRemainder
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

/-- The same actual projection family differs from the exact separately
weighted Green fields by only the true projection-tail first jet. No coefficient
is replaced by its common limit. -/
theorem uniform_exact_background_circle_pair_error {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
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
    let a:=fun j t=>exactOuterAlpha p κ (z (ξ+t • v) j).1 (z (ξ+t • v) j).2 hp hq
    let b:=fun j t=>exactOuterBeta p κ (z (ξ+t • v) j).1 (z (ξ+t • v) j).2 hp hq
    let HU:=fun t:ℝ=>p • (∑j,FU j t)-∑j,a j t • G j t
    let HV:=fun t:ℝ=>p • (∑j,FV j t)-∑j,b j t • G j t
    HasDerivAt HU (deriv HU 0) 0 ∧ HasDerivAt HV (deriv HV 0) 0 ∧
      (‖HU 0‖+‖deriv HU 0‖)+(‖HV 0‖+‖deriv HV 0‖)≤
        C*(Real.exp (-(p*concentrationRate κ)))^(m-2) := by
  let :CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨P₁,Cr,hP₁,hCr,hrem⟩:=uniform_canonical_projection_circle_moving_jet hΩ hb hgraph hJ hk₀ hk hm hρ hK hsub hinside hsep
  refine ⟨P₁,2*(N+1)*Cr,hP₁,by positivity,?_⟩
  intro p κ hpP hκ hp hq z ξ hξ hz hnear v hv RU RV hspec htrace i θ X FU FV G a b HU HV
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
  have hp0:0<p:=zero_lt_one.trans hp
  have heps:0≤eps:=Real.rpow_nonneg (Real.exp_pos _).le _
  have he j:HasDerivAt (eU j) (deriv (eU j) 0) 0 ∧
      HasDerivAt (eV j) (deriv (eV j) 0) 0 ∧
      ‖eU j 0‖+‖deriv (eU j) 0‖≤Cr*eps/p ∧ ‖eV j 0‖+‖deriv (eV j) 0‖≤Cr*eps/p:=by
    have hr:=hrem p κ hpP hκ hp hq z ξ hξ hz hnear v hv RU RV htrace i j θ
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
  have hU:=finite_exact_weighted_jet_remainder FU G eU cU (fun j=>deriv (eU j) 0)
    (fun j=>(he j).1) hp0 (hident.mono (fun _ ht j=>(ht j).1)) (fun j=>(he j).2.2.1)
  have hV:=finite_exact_weighted_jet_remainder FV G eV cV (fun j=>deriv (eV j) 0)
    (fun j=>(he j).2.1) hp0 (hident.mono (fun _ ht j=>(ht j).2)) (fun j=>(he j).2.2.2)
  have hcu:cU=a:=rfl
  have hcv:cV=b:=rfl
  rw [hcu] at hU
  rw [hcv] at hV
  refine ⟨hU.1.differentiableAt.hasDerivAt,hV.1.differentiableAt.hasDerivAt,?_⟩
  have hfactor:(Fintype.card (Fin N):ℝ)*p*(Cr*eps/p)=(N:ℝ)*Cr*eps:=by
    simp only [Fintype.card_fin]
    field_simp
  have hUb:‖HU 0‖+‖deriv HU 0‖≤(N:ℝ)*Cr*eps:=hfactor ▸ hU.2
  have hVb:‖HV 0‖+‖deriv HV 0‖≤(N:ℝ)*Cr*eps:=hfactor ▸ hV.2
  change (‖HU 0‖+‖deriv HU 0‖)+(‖HV 0‖+‖deriv HV 0‖)≤2*(N+1)*Cr*eps
  nlinarith [mul_nonneg hCr.le heps]

end PlanarArxiv.Construction
