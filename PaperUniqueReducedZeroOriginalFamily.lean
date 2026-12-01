import UniqueReducedZeroOriginalFamily
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedOriginalStatement
import PaperUniqueReducedZeroActualContinuity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear Residual Residual.Spatial Matching MatchingGreen LinearInverse ProjectionCell Geometric NonlinearFixedPoint
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ReducedC1 ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- One actual chosen family, with ambient center regularity and joint
parameter continuity attached to the same literal fields. -/
structure ActualC1ReducedFamily {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (k₀ k₁ ρ H Cg m η Ccorr C p:ℝ) (χ:ℝ→ℝ) (K:Set (Fin N→E)) where
  d:(Icc k₀ k₁×K)→ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cg m K
  z:(Icc k₀ k₁×K)→(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)
  c:(Icc k₀ k₁×K)→(Fin N×Fin 2→ℝ)
  a:∀t,ActualNonlinearCorrection (d t) χ η Ccorr
  hdp:∀t,(d t).p=p
  hdk:∀t,(d t).κ=t.1
  hdx:∀t,(d t).ξ=t.2
  htube:∀t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hg)
    (fun x y=>canonicalGreen hΩ hb hg (x,y)) t.2‖<1
  hz:Continuous z
  hc:Continuous c
  ha:∀t,(a t).φ=closedDatumExtension (z t).1 ∧
    (a t).ψ=closedDatumExtension (z t).2 ∧ (a t).c=c t
  uf:Icc k₀ k₁→(Fin N→E)→E→ℝ
  vf:Icc k₀ k₁→(Fin N→E)→E→ℝ
  hfields:∀κ:Icc k₀ k₁,∀ξ:K,
    EqOn (uf κ ξ) (fun x=>(d (κ,ξ)).sumU x+(a (κ,ξ)).φ x) (closure Ω) ∧
    EqOn (vf κ ξ) (fun x=>(d (κ,ξ)).sumV x+(a (κ,ξ)).ψ x) (closure Ω)
  hforce:∀κ:Icc k₀ k₁,∀ξ:K,∀j:Fin N,
    nonlinearForce p ((κ:ℝ)*p) (uf κ ξ) (vf κ ξ) (ξ.val j) (3*ρ)=
      nonlinearForce p ((κ:ℝ)*p) (fun x=>(d (κ,ξ)).sumU x+(a (κ,ξ)).φ x)
        (fun x=>(d (κ,ξ)).sumV x+(a (κ,ξ)).ψ x) (ξ.val j) (3*ρ)
  joint_normalized_continuous:Continuous (fun t:Icc k₀ k₁×K=>
    (p^2/(canonicalOuterCoefficientU t.1*canonicalOuterCoefficientV t.1)) •
      (fun j:Fin N=>nonlinearForce p ((t.1:ℝ)*p)
        (fun x=>(d t).sumU x+(a t).φ x) (fun x=>(d t).sumV x+(a t).ψ x)
        ((t.2:Fin N→E) j) (3*ρ)))
  normalized_C1:∀κ:Icc k₀ k₁,∀ξ∈K,ContDiffAt ℝ 1
    (fun β j=>(canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ)⁻¹ •
      (p^2 • nonlinearForce p ((κ:ℝ)*p) (uf κ β) (vf κ β) (β j) (3*ρ))) ξ
  normalized_error:∀κ:Icc k₀ k₁,configurationC1Error K
    (fun β j=>(canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ)⁻¹ •
      (p^2 • nonlinearForce p ((κ:ℝ)*p) (uf κ β) (vf κ β) (β j) (3*ρ)))
    (fun β j=>canonicalInteractionGradient hΩ hb hg β j)≤C*Real.log p/p
  solution_C1_continuous:∀t₀:Icc k₀ k₁×K,∀ε>0,∀ᶠt in 𝓝 t₀,∀x∈closure Ω,
    |((d t).sumU x+(a t).φ x)-((d t₀).sumU x+(a t₀).φ x)|+
    ‖fderivWithin ℝ (fun y=>(d t).sumU y+(a t).φ y) (closure Ω) x-
      fderivWithin ℝ (fun y=>(d t₀).sumU y+(a t₀).φ y) (closure Ω) x‖+
    (|((d t).sumV x+(a t).ψ x)-((d t₀).sumV x+(a t₀).ψ x)|+
    ‖fderivWithin ℝ (fun y=>(d t).sumV y+(a t).ψ y) (closure Ω) x-
      fderivWithin ℝ (fun y=>(d t₀).sumV y+(a t₀).ψ y) (closure Ω) x‖)<ε

theorem actual_C1_reduced_family_exists {N : ℕ} {Ω : Set E}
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
    ∃H Cg P Ccorr C:ℝ,0≤H ∧ 0<Cg ∧ 0<P ∧ 0<Ccorr ∧ 0<C ∧
      ∀p≥P,Nonempty (ActualC1ReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η Ccorr C p χ K) := by
  classical
  obtain ⟨H,Cg,PG,M,Ccorr,C,hH,hCg,hPG,_hM,hCc,hC,hFamily⟩:=
    actual_original_reduced_C1 hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hK hinside hsep
      hσ hσ2 hη hη1 hηm hχb hχ hnear hχone hχcut hζ hζabs hone hcut
  have hsub:K⊆admissibleConfigurations N Ω:=by
    intro ξ hξ
    refine ⟨fun j=>hinside ξ hξ j (mem_ball_self (by linarith)),?_⟩
    intro i j hij heq
    have hi:ξ i∈ball (ξ i) (4*ρ):=mem_ball_self (by linarith)
    have hj:ξ i∈ball (ξ j) (4*ρ):=by simpa only [heq] using hi
    exact Set.disjoint_left.mp (hsep ξ hξ i j hij) hi hj
  obtain ⟨PF,_hPF,hForce⟩:=chosen_actual_force_joint_continuous
    (Cg:=Cg) (η:=η) (Ccorr:=Ccorr) hΩ hb hgraph hJ hk₀ hk hH hK hsub hχ.continuous hρ hinside
  obtain ⟨PS,_hPS,hSolution⟩:=chosen_actual_correction_closed_C1_continuous
    (ρ:=ρ) (Cg:=Cg) (η:=η) (Ccorr:=Ccorr) hΩ hb hgraph hJ hk₀ hk hH hK hsub hχ.continuous
  refine ⟨H,Cg,max PG (max PF PS),Ccorr,C,hH,hCg,hPG.trans_le (le_max_left _ _),hCc,hC,?_⟩
  intro p hp
  have hpG:PG≤p:=(le_max_left _ _).trans hp
  have hpF:PF≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpS:PS≤p:=(le_max_right _ _).trans ((le_max_right _ _).trans hp)
  obtain ⟨d,hdp,hdk,hdx,htube,z,c,hz,hc,_hsmall,a,ha,hAmbient⟩:=hFamily p hpG
  choose uf vf hfields hforce hAt hOn hErr using hAmbient
  have hjoint:=hForce p hpF d hdp hdk hdx (fun t=>(htube t).le) z c hz hc a ha
  have hsol:=hSolution p hpS d hdp hdk hdx (fun t=>(htube t).le) z c hz hc a ha
  exact ⟨{
    d:=d,z:=z,c:=c,a:=a,hdp:=hdp,hdk:=hdk,hdx:=hdx,htube:=htube,
    hz:=hz,hc:=hc,ha:=ha,uf:=uf,vf:=vf,hfields:=hfields,hforce:=hforce,
    joint_normalized_continuous:=hjoint.2,normalized_C1:=hAt,normalized_error:=hErr,
    solution_C1_continuous:=hsol.2
  }⟩

end PlanarArxiv.Construction
