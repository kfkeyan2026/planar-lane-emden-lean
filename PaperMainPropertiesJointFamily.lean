import MainPropertiesJointFamily
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperMainPropertiesJointRefined
import PaperFirstCorrectionActualFamily
import PaperUniqueReducedZeroOriginalFamily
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

theorem main_properties_joint_family_exists {N : ℕ} {Ω : Set E}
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
    ∃H Cg P Ccorr C B b Cold:ℝ,0≤H ∧ 0<Cg ∧ 0<P ∧ 0<Ccorr ∧ 0<C ∧ 0<B ∧ 0<b ∧ 0<Cold ∧
      ∀p≥P,∃A:ActualC1ReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η Ccorr Cold p χ K,
        ∃Bf:ActualRefinedForceFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η Ccorr C B b p χ K,
          A.d=Bf.d ∧ HEq A.a Bf.a ∧ A.uf=Bf.uf ∧ A.vf=Bf.vf := by
  classical
  obtain ⟨H,Cg,PG,M,Ccorr,C,B,b,Cold,hH,hCg,hPG,_hM,hCc,hC,hB,hbpos,hCold,hFamily⟩:=
    main_properties_joint_refined_map hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hK hinside hsep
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
  refine ⟨H,Cg,max PG (max PF PS),Ccorr,C,B,b,Cold,hH,hCg,
    hPG.trans_le (le_max_left _ _),hCc,hC,hB,hbpos,hCold,?_⟩
  intro p hpP
  have hpG:PG≤p:=(le_max_left _ _).trans hpP
  have hpF:PF≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hpS:PS≤p:=(le_max_right _ _).trans ((le_max_right _ _).trans hpP)
  obtain ⟨d,hdp,hdk,hdx,htube,z,c,hz,hc,_hsmall,a,ha,hAmbient⟩:=hFamily p hpG
  choose hp hq Zm heZm hmatch uf vf hfields hforce hOld hweights _hweighted hAt _hFnOn _hErrOn _hRemOn hC0 hC1 hRem using hAmbient
  have hjoint:=hForce p hpF d hdp hdk hdx (fun t=>(htube t).le) z c hz hc a ha
  have hsol:=hSolution p hpS d hdp hdk hdx (fun t=>(htube t).le) z c hz hc a ha
  let A:ActualC1ReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η Ccorr Cold p χ K:={
    d:=d,z:=z,c:=c,a:=a,hdp:=hdp,hdk:=hdk,hdx:=hdx,htube:=htube,
    hz:=hz,hc:=hc,ha:=ha,uf:=uf,vf:=vf,hfields:=hfields,hforce:=hforce,
    joint_normalized_continuous:=hjoint.2,normalized_C1:=fun κ=>(hOld κ).1,
    normalized_error:=fun κ=>(hOld κ).2.2,solution_C1_continuous:=hsol.2
  }
  let F:=fun κ:Icc k₀ k₁=>actualNormalizedForceConfiguration hΩ hb hgraph p κ ρ (hp κ) (hq κ) (Zm κ) (uf κ) (vf κ)
  let Bf:ActualRefinedForceFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η Ccorr C B b p χ K:={
    d:=d,a:=a,hdp:=hdp,hdk:=hdk,hdx:=hdx,hp:=hp,hq:=hq,Zm:=Zm,
    matching_eq:=heZm,matching_germ:=hmatch,uf:=uf,vf:=vf,fields_eq:=hfields,force_eq:=hforce,
    F:=F,normalized_eq:=fun _=>rfl,weights:=hweights,
    force_C1:=fun κ ξ hξ=>(hAt κ ξ hξ).1,
    error_C1:=fun κ ξ hξ=>(hAt κ ξ hξ).2.1,
    error_C0:=hC0,error_full_C1:=hC1,
    remainder_C1:=fun κ ξ hξ=>(hAt κ ξ hξ).2.2,remainder_bound:=hRem
  }
  exact ⟨A,Bf,rfl,HEq.rfl,rfl,rfl⟩

end PlanarArxiv.Construction
