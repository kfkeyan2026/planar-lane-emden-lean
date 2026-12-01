import ReducedOriginalStatement
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedOriginalForceFamilyC1
import PaperReducedActualCorrectedForceErrorIntegrated
import PaperReducedActualCorrectionForceC0
import PaperReducedC1ForceConfigurationEndpointIntegrated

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

/-- Original Proposition 5.4. The same actual nonlinear correction family
is constructed before the reduced force is defined. Its literal force has
a genuine ambient C1 extension at every point of the original compact
configuration set, including boundary points. The full value supremum plus
full Frechet derivative supremum has a uniform logarithmic rate, with all
constants chosen before p, kappa and the configuration. No force regularity
or differentiated outer-field estimate is assumed. -/
theorem actual_original_reduced_C1 {N : ℕ} {Ω : Set E}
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
    ∃H Cg P M Ccorr C:ℝ,
      0≤H ∧ 0<Cg ∧ 0<P ∧ 0<M ∧ 0<Ccorr ∧ 0<C ∧ ∀p≥P,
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
      ∀κ:Icc k₀ k₁,∃uf vf:(Fin N→E)→E→ℝ,
        (∀ξ:K,EqOn (uf ξ) (fun x=>(d (κ,ξ)).sumU x+(a (κ,ξ)).φ x) (closure Ω) ∧
          EqOn (vf ξ) (fun x=>(d (κ,ξ)).sumV x+(a (κ,ξ)).ψ x) (closure Ω)) ∧
        (∀ξ:K,∀j:Fin N,
          nonlinearForce p ((κ:ℝ)*p) (uf ξ) (vf ξ) (ξ.val j) (3*ρ)=
            nonlinearForce p ((κ:ℝ)*p)
              (fun x=>(d (κ,ξ)).sumU x+(a (κ,ξ)).φ x)
              (fun x=>(d (κ,ξ)).sumV x+(a (κ,ξ)).ψ x) (ξ.val j) (3*ρ)) ∧
        let Fn:=fun ξ j=>(canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ)⁻¹ •
          (p^2 • nonlinearForce p ((κ:ℝ)*p) (uf ξ) (vf ξ) (ξ j) (3*ρ))
        (∀ξ∈K,ContDiffAt ℝ 1 Fn ξ) ∧ ContDiffOn ℝ 1 Fn K ∧
          configurationC1Error K Fn (fun ξ j=>canonicalInteractionGradient hΩ hb hgraph ξ j)≤
            C*Real.log p/p := by
  classical
  let Kplus:=cthickening (ρ/16) K
  obtain ⟨H,Cg,Hp,Cgp,PG,M,Ccorr,Cbound,A,hH,hCg,_hHp,_hCgp,hPG,hM,hCc,hCb,hA,hFamily⟩ :=
    original_reduced_force_same_family_C1 hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hK hinside hsep
      hσ hσ2 hη hη1 hηm hχb hχ hnear hχone hχcut hζ hζabs hone hcut
  obtain ⟨_hKp,hKKp,_hρg,_hinsidep,_hsepp⟩ := configuration_cthickening_geometry hK hρ hinside hsep
  have hsub:K⊆admissibleConfigurations N Ω := by
    intro ξ hξ
    refine ⟨fun j=>hinside ξ hξ j (mem_ball_self (by linarith)),?_⟩
    intro i j hij heq
    have hi:ξ i∈ball (ξ i) (4*ρ):=mem_ball_self (by linarith)
    have hj:ξ i∈ball (ξ j) (4*ρ):=by simpa only [heq] using hi
    exact Set.disjoint_left.mp (hsep ξ hξ i j hij) hi hj
  have hm2:2 < m:=by linarith
  let Ac:=A+2*(N:ℝ)*Cbound
  have hAc:0≤Ac:=by dsimp [Ac]; positivity
  obtain ⟨PB,CB,_hPB,hCB,hQuant⟩ := actual_corrected_force_operator_error
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm2 hρ hK hsub hinside hsep
  obtain ⟨PZ,CZ,_hPZ,hCZ,hZero⟩ := actual_correction_force_C0
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg.le hCg.le hK hinside hsep
      hσ hσ2 hη hη1 hηm hχb (hχ.of_le (by norm_num)) hnear hCc
  obtain ⟨PE,C,_hPE,hC,hEndpoint⟩ := nonlinearForce_configuration_C1_from_full_jets
    hΩ hb hgraph hholder hα₀ hα₀1 hρ hk₀ hk hm2 hη hCZ.le (add_nonneg hCB.le hAc) hK hinside hsep
  refine ⟨H,Cg,max PG (max PB (max PZ PE)),M,Ccorr,C,hH,hCg,
    hPG.trans_le (le_max_left _ _),hM,hCc,hC,?_⟩
  intro p hp
  have hpG:PG≤p:=(le_max_left _ _).trans hp
  have hpB:PB≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpZ:PZ≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hpE:PE≤p:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  obtain ⟨dp,hdpp,hdkp,hdxp,htubep,wp,d,hdp,hdk,hdx,htube,hident,z,c,hz,hc,hsmall,a,ha,hAmbient⟩ := hFamily p hpG
  refine ⟨d,hdp,hdk,hdx,htube,z,c,hz,hc,hsmall,a,ha,?_⟩
  intro κ
  obtain ⟨Za,hZa,hZaC,hZaAt,hwpZa,hJoint,hCircle,hp1,hq1,Zm,RU,RV,hZm,hez,hs,hmatch,hspec,heBG,hBG,heFields,hForce⟩ := hAmbient κ
  let PU:=fun ξ x=>∑j,matchedProjectionU hΩ hb hgraph p κ hp1 hq1 ξ (Zm ξ) (RU ξ) j x
  let PV:=fun ξ x=>∑j,matchedProjectionV hΩ hb hgraph p κ hp1 hq1 ξ (Zm ξ) (RV ξ) j x
  let uf:=fun ξ x=>PU ξ x+closedDatumExtension (Za ξ).1.1 x
  let vf:=fun ξ x=>PV ξ x+closedDatumExtension (Za ξ).1.2 x
  refine ⟨uf,vf,heFields,fun ξ j=>(hForce j).2 ξ |>.1,?_⟩
  apply hEndpoint p κ hpE κ.property uf vf (fun ξ hξ j θ=>(hForce j).1 ξ hξ θ)
  · have htotal:=hQuant p κ hpB κ.property hp1 hq1 (interior Kplus) isOpen_interior hKKp
      Zm hZm (fun β hβ=>⟨(hmatch β hβ).2.le,(hmatch β hβ).1⟩)
      RU RV (fun β hβ=>hspec ⟨β,interior_subset hβ⟩)
      (fun ξ=>closedDatumExtension (Za ξ).1.1) (fun ξ=>closedDatumExtension (Za ξ).1.2)
      (fun β hβ x hx=>hBG.contDiffAt ((isOpen_interior.prod hΩ).mem_nhds ⟨hβ,hx⟩))
      (fun ξ hξ x hx hf=>hJoint ⟨ξ,hξ⟩ x hx hf) η Ac hAc
      (fun ξ hξ j θ=>((hCircle j).2.2.2 ξ hξ θ).2.2)
    exact fun ξ hξ j θ=>(htotal ξ hξ j θ).2.2
  · intro ξ hξ j
    let t:Icc k₀ k₁×K:=(κ,⟨ξ,hξ⟩)
    have hb0:=hZero (d t) (by simpa only [hdp] using hpZ) (a t) j
    rw [hdp,hdk,hdx] at hb0
    have he:nonlinearForce p ((κ:ℝ)*p) (uf ξ) (vf ξ) (ξ j) (3*ρ)=
        nonlinearForce p ((κ:ℝ)*p) (fun x=>(d t).sumU x+(a t).φ x)
          (fun x=>(d t).sumV x+(a t).ψ x) (ξ j) (3*ρ):=(hForce j).2 ⟨ξ,hξ⟩ |>.1
    rw [he]
    simpa only [smul_smul,div_eq_mul_inv,mul_comm] using hb0

end PlanarArxiv.Construction
