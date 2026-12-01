import MainPropertiesJointRefined
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperMainPropertiesJointCircle
import PaperRefinedNormalizedConfigurationEndpoint
import PaperRefinedActualWeightedExpansion
import RefinedConfigurationRemainderSum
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

/-- Original Proposition 5.6 for the same actual nonlinear correction family.
The exact finite-exponent weights retain separate C0 and C1 exponential
errors, and the true full configuration expansion has a uniform p^-2 bound. -/
theorem main_properties_joint_refined_map {N : ℕ} {Ω : Set E}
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
    ∃H Cg P M Ccorr C B b Cold:ℝ,
      0≤H ∧ 0<Cg ∧ 0<P ∧ 0<M ∧ 0<Ccorr ∧ 0<C ∧ 0<B ∧ 0<b ∧ 0<Cold ∧ ∀p≥P,
      ∃d:(Icc k₀ k₁×K)→ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cg m K,
        (∀t,(d t).p=p) ∧ (∀t,(d t).κ=t.1) ∧ (∀t,(d t).ξ=t.2) ∧
        (∀t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
          (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2‖<1) ∧
      ∃z:(Icc k₀ k₁×K)→(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      ∃c:(Icc k₀ k₁×K)→(Fin N×Fin 2→ℝ),
        Continuous z ∧ Continuous c ∧
        (∀t,‖z t‖≤M*(Real.exp (-(p*concentrationRate t.1)))^η) ∧
      ∃a:∀t,ActualNonlinearCorrection (d t) χ η Ccorr,
        (∀t,(a t).φ=closedDatumExtension (z t).1 ∧
          (a t).ψ=closedDatumExtension (z t).2 ∧ (a t).c=c t) ∧
      ∀κ:Icc k₀ k₁,∃(hp:1<p) (hq:1<(κ:ℝ)*p),
        ∃Zm:(Fin N→E)→Fin N→ℝ×ℝ,
          (∀ξ:K,(d (κ,ξ)).z=Zm ξ) ∧
          (∀ξ∈K,∀ᶠ β in 𝓝 ξ,‖Zm β-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
            (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β‖≤1 ∧
            matchingSystem p κ (canonicalRobin hΩ hb hgraph)
              (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β (Zm β)=0) ∧
        ∃uf vf:(Fin N→E)→E→ℝ,
          (∀ξ:K,EqOn (uf ξ) (fun x=>(d (κ,ξ)).sumU x+(a (κ,ξ)).φ x) (closure Ω) ∧
            EqOn (vf ξ) (fun x=>(d (κ,ξ)).sumV x+(a (κ,ξ)).ψ x) (closure Ω)) ∧
          (∀ξ:K,∀j:Fin N,
            nonlinearForce p ((κ:ℝ)*p) (uf ξ) (vf ξ) (ξ.val j) (3*ρ)=
              nonlinearForce p ((κ:ℝ)*p)
                (fun x=>(d (κ,ξ)).sumU x+(a (κ,ξ)).φ x)
                (fun x=>(d (κ,ξ)).sumV x+(a (κ,ξ)).ψ x) (ξ.val j) (3*ρ)) ∧
          (let F0:=fun ξ j=>(canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ)⁻¹ •
            (p^2 • nonlinearForce p ((κ:ℝ)*p) (uf ξ) (vf ξ) (ξ j) (3*ρ));
            (∀ξ∈K,ContDiffAt ℝ 1 F0 ξ) ∧ ContDiffOn ℝ 1 F0 K ∧
              configurationC1Error K F0 (canonicalInteractionGradient hΩ hb hgraph)≤
                Cold*Real.log p/p) ∧
          let α:=fun ξ j=>exactOuterAlpha p κ (Zm ξ j).1 (Zm ξ j).2 hp hq
          let β:=fun ξ j=>exactOuterBeta p κ (Zm ξ j).1 (Zm ξ j).2 hp hq
          let Fn:=actualNormalizedForceConfiguration hΩ hb hgraph p κ ρ hp hq Zm uf vf
          let G:=actualWeightedReducedConfiguration hΩ hb hgraph p κ hp hq Zm
          let Err:=fun ξ i=>Fn ξ i-G ξ i
          let Rem:=fun ξ i=>Fn ξ i-canonicalInteractionGradient hΩ hb hgraph ξ i+
            (4*Real.pi*(1+1/(κ:ℝ))/p) • canonicalRefinedInteractionTerm hΩ hb hgraph ξ i
          let ε:=Real.exp (-(p*concentrationRate κ))
          (∀ξ∈K,∀i,b≤α ξ i ∧ b≤β ξ i ∧ |α ξ i|+|β ξ i|≤B) ∧
          (∀ξ∈K,∀i,Fn ξ i=DeGiorgi.smoothGradField (canonicalRobin hΩ hb hgraph) (ξ i)-
            ∑j∈Finset.univ.erase i,(α ξ j/α ξ i+β ξ j/β ξ i) •
              DeGiorgi.smoothGradField (fun x=>canonicalGreen hΩ hb hgraph (x,ξ j)) (ξ i)+Err ξ i) ∧
          (∀ξ∈K,ContDiffAt ℝ 1 Fn ξ ∧ ContDiffAt ℝ 1 Err ξ ∧ ContDiffAt ℝ 1 Rem ξ) ∧
          ContDiffOn ℝ 1 Fn K ∧ ContDiffOn ℝ 1 Err K ∧ ContDiffOn ℝ 1 Rem K ∧
          sSup (insert 0 ((fun ξ=>‖Err ξ‖) '' K))≤C*(ε^(m-2)+p*ε^η) ∧
          configurationC1Error K Err 0≤C*(ε^(m-2)+p^2*ε^η) ∧
          configurationC1Error K Rem 0≤C/p^2 := by
  classical
  obtain ⟨H,Cg,PG,M,Ccorr,A₀,A₁,Cold,hH,hCg,hPG,hM,hCc,hA₀,hA₁,hCold,hFamily⟩ :=
    main_properties_joint_circle_family hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hK hinside hsep
      hσ hσ2 hη hη1 hηm hχb hχ hnear hχone hχcut hζ hζabs hone hcut
  have hsub:K⊆admissibleConfigurations N Ω := by
    intro ξ hξ
    refine ⟨fun j=>hinside ξ hξ j (mem_ball_self (by linarith)),?_⟩
    intro i j hij heq
    have hi:ξ i∈ball (ξ i) (4*ρ):=mem_ball_self (by linarith)
    have hj:ξ i∈ball (ξ j) (4*ρ):=by simpa only [heq] using hi
    exact Set.disjoint_left.mp (hsep ξ hξ i j hij) hi hj
  have hm2:2 < m:=by linarith
  obtain ⟨PE,CE,_hPE,hCE,hEndpoint⟩:=actual_normalized_configuration_error_from_circle_jets
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm2 hρ hη hA₀.le hA₁.le hK hsub hinside hsep
  obtain ⟨PR,CR,_hPR,hCR,hRate⟩:=refined_two_scale_rates hk₀ hk hm2 hη hA₀.le hA₁.le
  obtain ⟨PW,CW,_hPW,hCW,hWeighted⟩:=uniform_actual_weighted_reduced_expansion
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hK hsub
  obtain ⟨PC,B,b,_hPC,hB,hbpos,hCoeff⟩:=uniform_actual_exact_coefficient_regular_bounds
    hΩ hb hgraph hJ hk₀ hk hK hsub
  let C:=max CE (2*(2*CE*CR+CW))
  have hC:0<C:=hCE.trans_le (le_max_left _ _)
  have hCEbig:CE≤C:=le_max_left _ _
  have hCRbig:2*(2*CE*CR+CW)≤C:=le_max_right _ _
  refine ⟨H,Cg,max PG (max PE (max PR (max PW PC))),M,Ccorr,C,B,b,Cold,
    hH,hCg,hPG.trans_le (le_max_left _ _),hM,hCc,hC,hB,hbpos,hCold,?_⟩
  intro p hpP
  have hpG:PG≤p:=(le_max_left _ _).trans hpP
  have hpE:PE≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hpR:PR≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))
  have hpW:PW≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP)))
  have hpC:PC≤p:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP)))
  obtain ⟨d,hdp,hdk,hdx,htube,z,c,hz,hc,hsmall,a,ha,hAmbient⟩:=hFamily p hpG
  refine ⟨d,hdp,hdk,hdx,htube,z,c,hz,hc,hsmall,a,ha,?_⟩
  intro κ
  obtain ⟨hp,hq,Zm,heZm,hmatch,uf,vf,heFields,hForce,hOld,hCircle⟩:=hAmbient κ
  refine ⟨hp,hq,Zm,heZm,hmatch,uf,vf,heFields,hForce,hOld,?_⟩
  dsimp only
  let α:=fun ξ j=>exactOuterAlpha p κ (Zm ξ j).1 (Zm ξ j).2 hp hq
  let β:=fun ξ j=>exactOuterBeta p κ (Zm ξ j).1 (Zm ξ j).2 hp hq
  let Fn:=actualNormalizedForceConfiguration hΩ hb hgraph p κ ρ hp hq Zm uf vf
  let G:=actualWeightedReducedConfiguration hΩ hb hgraph p κ hp hq Zm
  let Err:=fun ξ i=>Fn ξ i-G ξ i
  let Hrem:=fun ξ i=>G ξ i-canonicalInteractionGradient hΩ hb hgraph ξ i+
    (4*Real.pi*(1+1/(κ:ℝ))/p) • canonicalRefinedInteractionTerm hΩ hb hgraph ξ i
  let Rem:=fun ξ i=>Fn ξ i-canonicalInteractionGradient hΩ hb hgraph ξ i+
    (4*Real.pi*(1+1/(κ:ℝ))/p) • canonicalRefinedInteractionTerm hΩ hb hgraph ξ i
  let ε:=Real.exp (-(p*concentrationRate κ))
  have he:=hEndpoint p κ hpE κ.property hp hq Zm hmatch uf vf
    (fun ξ hξ i θ=>(hCircle ξ hξ i θ).1)
    (fun ξ hξ i θ=>(hCircle ξ hξ i θ).2.2)
  have hrate:=hRate p κ hpR κ.property
  have hr0:0≤ε^(m-2)+p*ε^η:=hrate.1
  have hr1:0≤ε^(m-2)+p^2*ε^η:=hr0.trans hrate.2.1
  have hw ξ (hξ:ξ∈K) i:
      ContDiffAt ℝ 1 (fun y=>Hrem y i) ξ ∧
        ‖Hrem ξ i‖+‖fderiv ℝ (fun y=>Hrem y i) ξ‖≤CW/p^2:=
    hWeighted p κ hpW κ.property hp hq Zm ξ hξ (hmatch ξ hξ) i
  have hsum:=configuration_remainder_sum_bound
    (e:=Err) (h:=Hrem) (K:=K)
    (show 0≤(2*CE*CR)/p^2 by positivity) (show 0≤CW/p^2 by positivity)
    (fun ξ hξ i=>contDiffAt_pi.mp (he.1 ξ hξ).2.2 i)
    (fun ξ hξ i=>(hw ξ hξ i).1)
    (fun ξ hξ i=>by
      have hh:=he.2.1 ξ hξ i
      calc
        _ ≤ CE*(ε^(m-2)+p*ε^η)+CE*(ε^(m-2)+p^2*ε^η):=add_le_add hh.1 hh.2
        _ ≤ CE*(CR/p^2)+CE*(CR/p^2):=add_le_add
          (mul_le_mul_of_nonneg_left (hrate.2.1.trans hrate.2.2.1) hCE.le)
          (mul_le_mul_of_nonneg_left hrate.2.2.1 hCE.le)
        _ = _:=by ring)
    (fun ξ hξ i=>(hw ξ hξ i).2)
  have hid:(fun ξ i=>Err ξ i+Hrem ξ i)=Rem:=by
    funext ξ i
    dsimp only [Err,Hrem,Rem]
    abel
  rw [hid] at hsum
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro ξ hξ i
    have hh:=hCoeff p κ hpC κ.property hp hq Zm ξ hξ (hmatch ξ hξ) i
    exact ⟨hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2⟩
  · intro ξ _ i
    change Fn ξ i=G ξ i+Err ξ i
    dsimp only [Err]
    abel
  · exact fun ξ hξ=>⟨(he.1 ξ hξ).1,(he.1 ξ hξ).2.2,hsum.1 ξ hξ⟩
  · exact fun ξ hξ=>((he.1 ξ hξ).1).contDiffWithinAt
  · exact fun ξ hξ=>((he.1 ξ hξ).2.2).contDiffWithinAt
  · exact fun ξ hξ=>(hsum.1 ξ hξ).contDiffWithinAt
  · exact he.2.2.2.1.trans (mul_le_mul_of_nonneg_right hCEbig hr0)
  · exact he.2.2.2.2.trans (mul_le_mul_of_nonneg_right hCEbig hr1)
  · calc
      _ ≤ 2*((2*CE*CR)/p^2+CW/p^2):=hsum.2
      _ = (2*(2*CE*CR+CW))/p^2:=by ring
      _ ≤ C/p^2:=div_le_div_of_nonneg_right hCRbig (sq_nonneg p)

end PlanarArxiv.Construction
