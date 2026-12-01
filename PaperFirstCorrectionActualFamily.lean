import FirstCorrectionActualFamily
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperRefinedOriginalStatement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear Residual Residual.Spatial Matching MatchingGreen LinearInverse ProjectionCell Geometric
  NonlinearFixedPoint ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ReducedC1 ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- One actual solution family retains the exact normalized force and both
refined error scales for subsequent selection of its own centers. -/
structure ActualRefinedForceFamily {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (k₀ k₁ ρ H Cg m η Ccorr C B b p:ℝ) (χ:ℝ→ℝ) (K:Set (Fin N→E)) where
  d:(Icc k₀ k₁×K)→ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cg m K
  a:∀t,ActualNonlinearCorrection (d t) χ η Ccorr
  hdp:∀t,(d t).p=p
  hdk:∀t,(d t).κ=t.1
  hdx:∀t,(d t).ξ=t.2
  hp:∀_κ:Icc k₀ k₁,1<p
  hq:∀κ:Icc k₀ k₁,1<(κ:ℝ)*p
  Zm:Icc k₀ k₁→(Fin N→E)→Fin N→ℝ×ℝ
  matching_eq:∀κ:Icc k₀ k₁,∀ξ:K,(d (κ,ξ)).z=Zm κ ξ
  matching_germ:∀κ:Icc k₀ k₁,∀ξ∈K,∀ᶠ y in 𝓝 ξ,
    ‖Zm κ y-leadingConfiguration κ (canonicalRobin hΩ hb hg)
      (fun x q=>canonicalGreen hΩ hb hg (x,q)) y‖≤1 ∧
    matchingSystem p κ (canonicalRobin hΩ hb hg)
      (fun x q=>canonicalGreen hΩ hb hg (x,q)) y (Zm κ y)=0
  uf:Icc k₀ k₁→(Fin N→E)→E→ℝ
  vf:Icc k₀ k₁→(Fin N→E)→E→ℝ
  fields_eq:∀κ:Icc k₀ k₁,∀ξ:K,
    EqOn (uf κ ξ) (fun x=>(d (κ,ξ)).sumU x+(a (κ,ξ)).φ x) (closure Ω) ∧
    EqOn (vf κ ξ) (fun x=>(d (κ,ξ)).sumV x+(a (κ,ξ)).ψ x) (closure Ω)
  force_eq:∀κ:Icc k₀ k₁,∀ξ:K,∀i:Fin N,
    nonlinearForce p ((κ:ℝ)*p) (uf κ ξ) (vf κ ξ) (ξ.val i) (3*ρ)=
      nonlinearForce p ((κ:ℝ)*p) (fun x=>(d (κ,ξ)).sumU x+(a (κ,ξ)).φ x)
        (fun x=>(d (κ,ξ)).sumV x+(a (κ,ξ)).ψ x) (ξ.val i) (3*ρ)
  F:Icc k₀ k₁→(Fin N→E)→Fin N→E
  normalized_eq:∀κ:Icc k₀ k₁,F κ=
    actualNormalizedForceConfiguration hΩ hb hg p κ ρ (hp κ) (hq κ) (Zm κ) (uf κ) (vf κ)
  weights:∀κ:Icc k₀ k₁,∀ξ∈K,∀i:Fin N,
    let α:=exactOuterAlpha p κ (Zm κ ξ i).1 (Zm κ ξ i).2 (hp κ) (hq κ)
    let β:=exactOuterBeta p κ (Zm κ ξ i).1 (Zm κ ξ i).2 (hp κ) (hq κ)
    b≤α ∧ b≤β ∧ |α|+|β|≤B
  force_C1:∀κ:Icc k₀ k₁,∀ξ∈K,ContDiffAt ℝ 1 (F κ) ξ
  error_C1:∀κ:Icc k₀ k₁,∀ξ∈K,ContDiffAt ℝ 1
    (fun y i=>F κ y i-actualWeightedReducedConfiguration hΩ hb hg p κ (hp κ) (hq κ) (Zm κ) y i) ξ
  error_C0:∀κ:Icc k₀ k₁,
    let Err:=fun y i=>F κ y i-actualWeightedReducedConfiguration hΩ hb hg p κ (hp κ) (hq κ) (Zm κ) y i
    let ε:=Real.exp (-(p*concentrationRate κ))
    sSup (insert 0 ((fun ξ=>‖Err ξ‖) '' K))≤C*(ε^(m-2)+p*ε^η)
  error_full_C1:∀κ:Icc k₀ k₁,
    let Err:=fun y i=>F κ y i-actualWeightedReducedConfiguration hΩ hb hg p κ (hp κ) (hq κ) (Zm κ) y i
    let ε:=Real.exp (-(p*concentrationRate κ))
    configurationC1Error K Err 0≤C*(ε^(m-2)+p^2*ε^η)
  remainder_C1:∀κ:Icc k₀ k₁,∀ξ∈K,ContDiffAt ℝ 1
    (fun y i=>F κ y i-canonicalInteractionGradient hΩ hb hg y i+
      (4*Real.pi*(1+1/(κ:ℝ))/p) • canonicalRefinedInteractionTerm hΩ hb hg y i) ξ
  remainder_bound:∀κ:Icc k₀ k₁,
    let R:=fun y i=>F κ y i-canonicalInteractionGradient hΩ hb hg y i+
      (4*Real.pi*(1+1/(κ:ℝ))/p) • canonicalRefinedInteractionTerm hΩ hb hg y i
    configurationC1Error K R 0≤C/p^2

theorem actual_refined_force_family_exists {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ σ η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀j,ball (ξ j) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ ζ : ℝ → ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχone : ∀s,0 ≤ s → s ≤ ρ → χ s=1) (hχcut : ∀s,2*ρ ≤ s → χ s=0)
    (hζ : ContDiff ℝ ∞ ζ) (hζabs : ∀s≥0,|ζ s| ≤ 1)
    (hone : ∀s,0 ≤ s → s ≤ 13*ρ/4 → ζ s=1) (hcut : ∀s,7*ρ/2 ≤ s → ζ s=0) :
    ∃H Cg P Ccorr C B b:ℝ,0≤H ∧ 0<Cg ∧ 0<P ∧ 0<Ccorr ∧ 0<C ∧ 0<B ∧ 0<b ∧
      ∀p≥P,Nonempty (ActualRefinedForceFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η Ccorr C B b p χ K) := by
  classical
  obtain ⟨H,Cg,P,M,Ccorr,C,B,b,hH,hCg,hP,_hM,hCc,hC,hB,hbpos,hFamily⟩:=
    actual_original_refined_reduced_map hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hK hinside hsep
      hσ hσ2 hη hη1 hηm hχb hχ hnear hχone hχcut hζ hζabs hone hcut
  refine ⟨H,Cg,P,Ccorr,C,B,b,hH,hCg,hP,hCc,hC,hB,hbpos,?_⟩
  intro p hpP
  obtain ⟨d,hdp,hdk,hdx,_htube,_z,_c,_hz,_hc,_hsmall,a,_ha,hAmbient⟩:=hFamily p hpP
  choose hp hq Zm heZm hmatch uf vf hfields hforce hweights _hweighted hAt _hFnOn _hErrOn _hRemOn hC0 hC1 hRem using hAmbient
  let F:=fun κ:Icc k₀ k₁=>actualNormalizedForceConfiguration hΩ hb hgraph p κ ρ (hp κ) (hq κ) (Zm κ) (uf κ) (vf κ)
  exact ⟨{
    d:=d,a:=a,hdp:=hdp,hdk:=hdk,hdx:=hdx,hp:=hp,hq:=hq,Zm:=Zm,
    matching_eq:=heZm,matching_germ:=hmatch,uf:=uf,vf:=vf,fields_eq:=hfields,force_eq:=hforce,
    F:=F,normalized_eq:=fun _=>rfl,weights:=hweights,
    force_C1:=fun κ ξ hξ=>(hAt κ ξ hξ).1,
    error_C1:=fun κ ξ hξ=>(hAt κ ξ hξ).2.1,
    error_C0:=hC0,error_full_C1:=hC1,
    remainder_C1:=fun κ ξ hξ=>(hAt κ ξ hξ).2.2,remainder_bound:=hRem
  }⟩

end PlanarArxiv.Construction
