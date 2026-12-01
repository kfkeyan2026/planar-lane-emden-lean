import ReducedOriginalForceFamilyC1
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedActualAmbientBackgroundFamily
import PaperReducedOriginalAmbientCircleFamily
import ReducedOriginalCircleForceAssembly
import ReducedForceLocalCongruence
import PaperReducedOriginalAmbientCorrectionFamily
import PaperReducedActualCorrectionCircleValueBound
import ReducedOriginalCircleCorrectionData
import ReducedCorrectionCircleOperatorBound
import PaperReducedActualCorrectionJointC1
import PaperReducedActualCorrectionMovingGradient
import PaperCorrectionNeighborhoodFamilyC1
import PaperCorrectionOriginalRadiusSupply
import PaperCorrectionActualFamilyParameterPoisson
import PaperTransportOriginalCurveData
import PaperTransportCorrectionPointwiseBounds
import PaperCorrectionConstructDifferentialData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear Residual Residual.Spatial Matching MatchingGreen LinearInverse ProjectionCell Geometric
  NonlinearFixedPoint ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ReducedC1 ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Exposes the actual donor background and correction on the whole geometric
 neighbourhood, together with exact original-radius identities.
 A single original correction family has all Proposition 5.3 transport
bounds and the genuine joint value/gradient regularity required for 5.4.
The donor family is constructed on a real geometric neighbourhood first;
original compact-boundary points retain ambient derivatives and the original
physical radius. All thresholds precede the chosen p and family. -/
theorem original_reduced_force_same_family_C1 {N : ℕ} {Ω : Set E}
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
    let Kplus:=cthickening (ρ/16) K
    ∃H Cg Hp Cgp P M Ccorr Cbound A:ℝ,
      0 ≤ H ∧ 0 < Cg ∧ 0 ≤ Hp ∧ 0 < Cgp ∧ 0 < P ∧ 0 < M ∧ 0 < Ccorr ∧ 0 < Cbound ∧ 0 < A ∧
      ∀p≥P,
      ∃dp:(Icc k₀ k₁×Kplus)→ActualLinearBackground hΩ hb hgraph k₀ k₁ (15*ρ/16) Hp Cgp Cgp m Kplus,
        (∀t,(dp t).p=p) ∧ (∀t,(dp t).κ=t.1) ∧ (∀t,(dp t).ξ=t.2) ∧
        (∀t,‖(dp t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
          (fun x y => canonicalGreen hΩ hb hgraph (x,y)) t.2‖ < 1) ∧
      ∃wp:∀t,ActualNonlinearCorrection (dp t) χ η Ccorr,
      ∃d:(Icc k₀ k₁×K)→ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cg m K,
        (∀t,(d t).p=p) ∧ (∀t,(d t).κ=t.1) ∧ (∀t,(d t).ξ=t.2) ∧
        (∀t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
          (fun x y => canonicalGreen hΩ hb hgraph (x,y)) t.2‖ < 1) ∧
        (∀t,∀β:Kplus,(β:Fin N→E)=t.2 →
          (d t).z=(dp (t.1,β)).z ∧ EqOn (d t).sumU (dp (t.1,β)).sumU (closure Ω) ∧
          EqOn (d t).sumV (dp (t.1,β)).sumV (closure Ω)) ∧
      ∃z:(Icc k₀ k₁×K)→(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      ∃c:(Icc k₀ k₁×K)→(Fin N×Fin 2→ℝ),
        Continuous z ∧ Continuous c ∧
        (∀t,‖z t‖ ≤ M*(Real.exp (-(p*concentrationRate t.1)))^η) ∧
      ∃a:∀t,ActualNonlinearCorrection (d t) χ η Ccorr,
        (∀t,(a t).φ=closedDatumExtension (z t).1 ∧ (a t).ψ=closedDatumExtension (z t).2 ∧ (a t).c=c t) ∧
        ∀κ:Icc k₀ k₁,
        ∃Za:(Fin N→E)→((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin N×Fin 2→ℝ),
          (∀ξ:K,Za ξ=(z (κ,ξ),c (κ,ξ))) ∧ ContDiffOn ℝ 1 Za (interior Kplus) ∧
          (∀ξ∈K,ContDiffAt ℝ 1 Za ξ) ∧
          (∀β:Kplus,(wp (κ,β)).φ=closedDatumExtension (Za β).1.1 ∧
            (wp (κ,β)).ψ=closedDatumExtension (Za β).1.2 ∧ (wp (κ,β)).c=(Za β).2) ∧
          (∀ξ:K,∀x∈Ω,(∀j,15*ρ/16 < ‖x-(ξ:Fin N→E) j‖) →
            ContDiffAt ℝ 1 (fun z:(Fin N→E)×E =>
              ((closedDatumExtension (Za z.1).1.1 z.2,closedDatumExtension (Za z.1).1.2 z.2),
               (DeGiorgi.smoothGradField (closedDatumExtension (Za z.1).1.1) z.2,
                DeGiorgi.smoothGradField (closedDatumExtension (Za z.1).1.2) z.2))) ((ξ:Fin N→E),x)) ∧
          (∀j:Fin N,
          let F:(Fin N→E)×ℝ→ForceCircleJet := fun z =>
            actualForceCircleJet (fun ξ:Fin N→E => ξ j) (3*ρ)
              (fun ξ => closedDatumExtension (Za ξ).1.1)
              (fun ξ => closedDatumExtension (Za ξ).1.2) z.1 z.2
          ContDiffOn ℝ 1 F (K×ˢ(univ:Set ℝ)) ∧
            ContinuousOn (movingParameterDerivative F) (K×ˢ(univ:Set ℝ)) ∧
            (∀ξ∈K,∀θ:ℝ,HasFDerivAt (fun β => F (β,θ))
              (movingParameterDerivative F (ξ,θ)) ξ) ∧
            ∀ξ∈K,∀θ:ℝ,
              let ε:=(Real.exp (-(p*concentrationRate κ)))^η
              ‖F (ξ,θ)‖ ≤ A*ε ∧
              ‖movingParameterDerivative F (ξ,θ)‖ ≤ (2*(N:ℝ))*(Cbound*p*ε) ∧
              ‖p • F (ξ,θ)‖+‖p • movingParameterDerivative F (ξ,θ)‖ ≤
                (A+2*(N:ℝ)*Cbound)*p^2*ε ) ∧
          ∃(hp:1<p) (hq:1<(κ:ℝ)*p) (Zm:(Fin N→E)→Fin N→ℝ×ℝ)
            (RU RV:(Fin N→E)→Fin N→E→ℝ),
            ContDiffOn ℝ 1 Zm (interior Kplus) ∧
            (∀β:Kplus,(dp (κ,β)).z=Zm β) ∧
            (∀β:Kplus,∀j,physicalMatchingS p κ Zm j β∈Icc l u) ∧
            (∀β∈interior Kplus,
              matchingSystem p κ (canonicalRobin hΩ hb hgraph)
                (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) β (Zm β)=0 ∧
              ‖Zm β-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
                (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) β‖<1) ∧
            (∀β:Kplus,ActualProjectionSpec hΩ hb hgraph p κ hp hq β (Zm β) (RU β) (RV β)) ∧
            let PU:=fun ξ x=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq ξ (Zm ξ) (RU ξ) j x
            let PV:=fun ξ x=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq ξ (Zm ξ) (RV ξ) j x
            (∀β:Kplus,PU β=(dp (κ,β)).sumU ∧ PV β=(dp (κ,β)).sumV) ∧
            ContDiffOn ℝ 1 (physicalFullField PU PV) (interior Kplus×ˢΩ) ∧
            let uf:=fun ξ x=>PU ξ x+closedDatumExtension (Za ξ).1.1 x
            let vf:=fun ξ x=>PV ξ x+closedDatumExtension (Za ξ).1.2 x
            (∀ξ:K,EqOn (uf ξ) (fun x=>(d (κ,ξ)).sumU x+(a (κ,ξ)).φ x) (closure Ω) ∧
              EqOn (vf ξ) (fun x=>(d (κ,ξ)).sumV x+(a (κ,ξ)).ψ x) (closure Ω)) ∧
            ∀j:Fin N,
            let F:(Fin N→E)×ℝ→ForceCircleJet:=fun z=>actualForceCircleJet (fun ξ=>ξ j) (3*ρ) uf vf z.1 z.2
            (∀ξ∈K,∀θ:ℝ,ContDiffAt ℝ 1 F (ξ,θ)) ∧
            ∀ξ:K,
              nonlinearForce p ((κ:ℝ)*p) (uf ξ) (vf ξ) (ξ.val j) (3*ρ)=
                nonlinearForce p ((κ:ℝ)*p)
                  (fun x=>(d (κ,ξ)).sumU x+(a (κ,ξ)).φ x)
                  (fun x=>(d (κ,ξ)).sumV x+(a (κ,ξ)).ψ x) (ξ.val j) (3*ρ) ∧
              ContDiffAt ℝ 1 (fun β=>nonlinearForce p ((κ:ℝ)*p) (uf β) (vf β) (β j) (3*ρ)) ξ ∧
              HasFDerivAt (fun β=>nonlinearForce p ((κ:ℝ)*p) (uf β) (vf β) (β j) (3*ρ))
                (nonlinearForceDifferential p ((κ:ℝ)*p) (3*ρ)
                  (actualForceCircleJet (fun β=>β j) (3*ρ) uf vf)
                  (fun β θ=>movingParameterDerivative F (β,θ)) ξ) ξ := by
  classical
  intro Kplus
  obtain ⟨H,Cg,Hp,Cgp,PG,M,Ccorr,Cbound,A,hH,hCg,hHp,hCgp,hPG,hM,hCcorr,hCbound,hA,hFamily⟩ :=
    original_ambient_correction_circle_family hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hK hinside hsep
      hσ hσ2 hη hη1 hηm hχb hχ hnear hχone hχcut hζ hζabs hone hcut
  obtain ⟨hKp,hKKp,_hρg,hinsidep,hsepp⟩ := configuration_cthickening_geometry hK hρ hinside hsep
  have hsubp:Kplus⊆admissibleConfigurations N Ω := by
    intro ξ hξ
    refine ⟨fun j=>hinsidep ξ hξ j (mem_ball_self (by linarith)),?_⟩
    intro i j hij heq
    have hi:ξ i∈ball (ξ i) (4*(15*ρ/16)) := mem_ball_self (by linarith)
    have hj:ξ i∈ball (ξ j) (4*(15*ρ/16)) := by simpa only [heq] using hi
    exact Set.disjoint_left.mp (hsepp ξ hξ i j hij) hi hj
  obtain ⟨PB,_hPB,hBackground⟩ := actual_ambient_background_family
    (ρ:=15*ρ/16) (Cg:=Cgp) (Cr:=Cgp) hΩ hb hgraph hJ hk₀ hk hHp hKp hsubp
  refine ⟨H,Cg,Hp,Cgp,max PG PB,M,Ccorr,Cbound,A,hH,hCg,hHp,hCgp,
    hPG.trans_le (le_max_left _ _),hM,hCcorr,hCbound,hA,?_⟩
  intro p hp
  have hpG:PG≤p := (le_max_left _ _).trans hp
  have hpB:PB≤p := (le_max_right _ _).trans hp
  obtain ⟨dp,hdpp,hdkp,hdxp,htubep,wp,d,hdp,hdk,hdx,htube,hident,z,c,hz,hc,hsmall,a,ha,hAmbient⟩ := hFamily p hpG
  refine ⟨dp,hdpp,hdkp,hdxp,htubep,wp,d,hdp,hdk,hdx,htube,hident,z,c,hz,hc,hsmall,a,ha,?_⟩
  intro κ
  obtain ⟨Za,hZa,hZaC,hZaAt,hwpZa,hJoint,hCircle⟩ := hAmbient κ
  obtain ⟨hp1,hq1,Zm,RU,RV,hZm,hez,hs,hmatch,hspec,heBG,hBG⟩ :=
    hBackground p hpB dp hdpp hdkp hdxp (fun t=>(htubep t).le) κ
  refine ⟨Za,hZa,hZaC,hZaAt,hwpZa,hJoint,hCircle,hp1,hq1,Zm,RU,RV,hZm,hez,hs,hmatch,hspec,?_⟩
  dsimp only
  let PU:=fun ξ x=>∑j,matchedProjectionU hΩ hb hgraph p κ hp1 hq1 ξ (Zm ξ) (RU ξ) j x
  let PV:=fun ξ x=>∑j,matchedProjectionV hΩ hb hgraph p κ hp1 hq1 ξ (Zm ξ) (RV ξ) j x
  let uf:=fun ξ x=>PU ξ x+closedDatumExtension (Za ξ).1.1 x
  let vf:=fun ξ x=>PV ξ x+closedDatumExtension (Za ξ).1.2 x
  have heFields (ξ:K):EqOn (uf ξ) (fun x=>(d (κ,ξ)).sumU x+(a (κ,ξ)).φ x) (closure Ω) ∧
      EqOn (vf ξ) (fun x=>(d (κ,ξ)).sumV x+(a (κ,ξ)).ψ x) (closure Ω) := by
    let β:Kplus:=⟨ξ,interior_subset (hKKp ξ.property)⟩
    have he := hident (κ,ξ) β rfl
    constructor <;> intro x hx
    · change PU ξ x+closedDatumExtension (Za ξ).1.1 x=_
      rw [show PU ξ=(dp (κ,β)).sumU from (heBG β).1,hZa ξ,←(ha (κ,ξ)).1,←he.2.1 hx]
    · change PV ξ x+closedDatumExtension (Za ξ).1.2 x=_
      rw [show PV ξ=(dp (κ,β)).sumV from (heBG β).2,hZa ξ,←(ha (κ,ξ)).2.1,←he.2.2 hx]
  refine ⟨heBG,hBG,heFields,?_⟩
  intro j
  obtain ⟨hjet,hforce⟩ := original_circle_force_from_physical_fields hρ
    (show 0<p by linarith) (show 0<(κ:ℝ)*p by linarith) hinside hsep PU PV
    (fun ξ=>closedDatumExtension (Za ξ).1.1) (fun ξ=>closedDatumExtension (Za ξ).1.2)
    (fun ξ hξ x hx=>hBG.contDiffAt ((isOpen_interior.prod hΩ).mem_nhds ⟨hKKp hξ,hx⟩))
    (fun ξ hξ x hx hf=>hJoint ⟨ξ,hξ⟩ x hx hf) j
  refine ⟨fun ξ hξ θ=>(hjet ξ hξ θ).1,?_⟩
  intro ξ
  refine ⟨?_,hforce ξ ξ.property⟩
  apply nonlinearForce_congr_on_open hΩ ((heFields ξ).1.mono subset_closure)
    ((heFields ξ).2.mono subset_closure)
  intro θ
  apply hinside ξ ξ.property j
  simp only [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    circleNormal_norm,mul_one,abs_of_pos (by positivity : 0<3*ρ)]
  linarith

end PlanarArxiv.Construction
