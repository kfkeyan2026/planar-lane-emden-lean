import ReducedCanonicalBackgroundForceErrorIntegrated
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedCanonicalBackgroundCircleErrorIntegrated
import ReducedForceCirclePairAssembly

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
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

/-- The actual full force-circle jet of the original projected sum has
the common canonical normalized moving derivative error. -/
theorem uniform_canonical_background_force_jet_error {N:ℕ} {Ω:Set E}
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
    let B:=actualForceCircleJet (fun t:ℝ=>(ξ+t • v) i) (3*ρ)
      (fun t y=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq
        (ξ+t • v) (z (ξ+t • v)) (RU t) j y)
      (fun t y=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq
        (ξ+t • v) (z (ξ+t • v)) (RV t) j y)
    let L:=actualForceCircleJet (fun t:ℝ=>(ξ+t • v) i) (3*ρ)
      (fun t y=>canonicalOuterCoefficientU κ*canonicalGreenSum hΩ hb hgraph (ξ+t • v) y)
      (fun t y=>canonicalOuterCoefficientV κ*canonicalGreenSum hΩ hb hgraph (ξ+t • v) y)
    let H:=fun t:ℝ=>p • B t θ-L t θ
    HasDerivAt H (deriv H 0) 0 ∧ ‖H 0‖+‖deriv H 0‖≤
      C*((1+Real.log p)/p+(Real.exp (-(p*concentrationRate κ)))^(m-2)) := by
  let :CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨P,C,hP,hC,herror⟩:=uniform_canonical_background_circle_pair_error
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hK hsub hinside hsep
  refine ⟨P,C,hP,hC,?_⟩
  intro p κ hpP hκ hp hq z ξ hξ hz hnear v hv RU RV hspec htrace i θ B L H
  let path:=fun t:ℝ=>ξ+t • v
  let X:=fun t:ℝ=>ξ i+(3*ρ) • circleNormal θ+t • v i
  let PU:=fun j t=>matchedProjectionU hΩ hb hgraph p κ hp hq (path t) (z (path t)) (RU t) j
  let PV:=fun j t=>matchedProjectionV hΩ hb hgraph p κ hp hq (path t) (z (path t)) (RV t) j
  let KG:=fun j t y=>canonicalGreen hΩ hb hgraph (y,path t j)
  let FU:=fun j=>movingScalarGradientPair (PU j) X
  let FV:=fun j=>movingScalarGradientPair (PV j) X
  let G:=fun j t=>canonicalIndividualCirclePair hΩ hb hgraph ρ i j (path t) θ
  let HU:=fun t:ℝ=>p • (∑j,FU j t)-canonicalOuterCoefficientU κ • (∑j,G j t)
  let HV:=fun t:ℝ=>p • (∑j,FV j t)-canonicalOuterCoefficientV κ • (∑j,G j t)
  have he:=herror p κ hpP hκ hp hq z ξ hξ hz hnear v hv RU RV hspec htrace i θ
  change HasDerivAt HU (deriv HU 0) 0 ∧ HasDerivAt HV (deriv HV 0) 0 ∧ _ at he
  have hrep:=forcePairRepack_curve_bound HU HV he.1 he.2.1 he.2.2
  let R:=fun t=>forcePairRepack (HU t,HV t)
  change HasDerivAt R (deriv R 0) 0 ∧ _ at hrep
  have hXeq t:X t=path t i+(3*ρ) • circleNormal θ:=by dsimp [X,path]; module
  have hGval j t:G j t=(KG j t (X t),DeGiorgi.smoothGradField (KG j t) (X t)):=by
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
  have heq:H=ᶠ[𝓝 (0:ℝ)] R:=by
    filter_upwards [hspec,hspace] with t ht hsp
    have hopen:IsOpen {w:E×E|w.1∈Ω ∧ w.2∈Ω ∧ w.1≠w.2}:=
      (hΩ.preimage continuous_fst).inter ((hΩ.preimage continuous_snd).inter
        (isOpen_ne_fun continuous_fst continuous_snd))
    have hgD j:DifferentiableAt ℝ (KG j t) (X t):=by
      have hJ:DifferentiableAt ℝ (fun y:E=>(y,path t j)) (X t):=
        differentiableAt_id.prodMk (differentiableAt_const (path t j))
      have hKG:ContDiffAt ℝ 1 (canonicalGreen hΩ hb hgraph) (X t,path t j):=
        (canonicalGreen_contDiffOn_one hΩ hb hgraph).contDiffAt
          (hopen.mem_nhds ⟨hsp.1,(hsp.2 j).1,(hsp.2 j).2⟩)
      exact (hKG.differentiableAt (by norm_num)).comp (X t) hJ
    have hpu j:DifferentiableAt ℝ (PU j t) (X t):=((ht j).2.2.1.contDiffAt
      (mem_of_superset (hΩ.mem_nhds hsp.1) subset_closure)).differentiableAt (by norm_num)
    have hpv j:DifferentiableAt ℝ (PV j t) (X t):=((ht j).2.2.2.1.contDiffAt
      (mem_of_superset (hΩ.mem_nhds hsp.1) subset_closure)).differentiableAt (by norm_num)
    have hid:=normalized_force_pair_sum_identity (fun j=>PU j t) (fun j=>PV j t)
      (fun j=>KG j t) (X t) p (canonicalOuterCoefficientU κ) (canonicalOuterCoefficientV κ) hpu hpv hgD
    change _=forcePairRepack (HU t,HV t)
    dsimp only [HU,HV,FU,FV,movingScalarGradientPair]
    simp only [hGval]
    rw [hid]
    simp only [H,B,L,actualForceCircleJet,canonicalGreenSum,PU,PV,KG,path,hXeq]
  have hd:=hrep.1.congr_of_eventuallyEq heq
  refine ⟨hd.differentiableAt.hasDerivAt,?_⟩
  rw [heq.self_of_nhds,heq.deriv_eq]
  exact hrep.2

end PlanarArxiv.Construction
