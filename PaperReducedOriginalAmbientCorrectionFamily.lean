import ReducedOriginalAmbientCorrectionFamily
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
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
  NonlinearFixedPoint ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Exposes the actual donor background and correction on the whole geometric
 neighbourhood, together with exact original-radius identities.
 A single original correction family has all Proposition 5.3 transport
bounds and the genuine joint value/gradient regularity required for 5.4.
The donor family is constructed on a real geometric neighbourhood first;
original compact-boundary points retain ambient derivatives and the original
physical radius. All thresholds precede the chosen p and family. -/
theorem original_ambient_correction_transport_family {N : ℕ} {Ω : Set E}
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
    ∃H Cg Hp Cgp P M Ccorr Cbound:ℝ,
      0 ≤ H ∧ 0 < Cg ∧ 0 ≤ Hp ∧ 0 < Cgp ∧ 0 < P ∧ 0 < M ∧ 0 < Ccorr ∧ 0 < Cbound ∧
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
          (∀ξ:K,∀ν:Fin N→E,∀X:ℝ→E,∀v:E,HasDerivAt X v 0 → X 0∈Ω →
            let Zc := fun t:ℝ => Za ((ξ:Fin N→E)+t • ν)
            HasDerivAt (fun t => fderiv ℝ (closedDatumExtension (Zc t).1.1) (X t))
              (fderiv ℝ (fun y => closedDatumExtension (deriv (fun t => (Zc t).1.1) 0) y+
                fderiv ℝ (closedDatumExtension (Zc 0).1.1) y v) (X 0)) 0 ∧
            HasDerivAt (fun t => fderiv ℝ (closedDatumExtension (Zc t).1.2) (X t))
              (fderiv ℝ (fun y => closedDatumExtension (deriv (fun t => (Zc t).1.2) 0) y+
                fderiv ℝ (closedDatumExtension (Zc 0).1.2) y v) (X 0)) 0) ∧
          ∀ξ:K,∀i:Fin N,∀k:Fin 2,
          ∃D:ActualTransportDifferentialData (d (κ,ξ)) χ (a (κ,ξ)) i k,
            D.w=(fun t:ℝ => (Za ((ξ:Fin N→E)+t • configurationCoordinateDirection i k)).1) ∧
            D.dw=(fderiv ℝ Za ξ (configurationCoordinateDirection i k)).1 ∧
            D.dc=(fderiv ℝ Za ξ (configurationCoordinateDirection i k)).2 ∧
            let ε:=(Real.exp (-(p*concentrationRate κ)))^η
            starGauge Ω (fun _ => 1) (D.transportedU ζ)+starGauge Ω (fun _ => 1) (D.transportedV ζ) ≤ Cbound*p*ε ∧
            (∑j,|D.dc j|) ≤ Cbound*ε ∧
            (∀x∈Ω,|D.transportedU ζ x|+|D.transportedV ζ x| ≤ Cbound*p*ε) ∧
            ∀j:Fin N,∀x:E,|‖x-(ξ:Fin N→E) j‖-3*ρ| < ρ/8 →
              ContDiffAt ℝ 1 (D.transportedU ζ) x ∧ ContDiffAt ℝ 1 (D.transportedV ζ) x ∧
              |D.transportedU ζ x|+‖fderiv ℝ (D.transportedU ζ) x‖+
              |D.transportedV ζ x|+‖fderiv ℝ (D.transportedV ζ) x‖ ≤ Cbound*p*ε := by
  classical
  intro Kplus
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  obtain ⟨hKp,hKKp,hρg,Hp,Cgp,PN,M,Ccorr,hHp,hCgp,hPN,hM,hCcorr,hFamily⟩ :=
    actual_neighborhood_correction_family_C1 hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hK hinside hsep
      hσ hσ2 hη hη1 hηm hχb hχ hnear hχone hχcut
  obtain ⟨_,_,_,hinsidep,hsepp⟩ := configuration_cthickening_geometry hK hρ hinside hsep
  have hsub : K⊆admissibleConfigurations N Ω := by
    intro ξ hξ
    refine ⟨fun j => hinside ξ hξ j (mem_ball_self (by linarith)),?_⟩
    intro i j hij heq
    have hi : ξ i∈ball (ξ i) (4*ρ) := mem_ball_self (by linarith)
    have hj : ξ i∈ball (ξ j) (4*ρ) := by simpa only [heq] using hi
    exact Set.disjoint_left.mp (hsep ξ hξ i j hij) hi hj
  have hsubp : Kplus⊆admissibleConfigurations N Ω := by
    intro ξ hξ
    refine ⟨fun j => hinsidep ξ hξ j (mem_ball_self (by linarith)),?_⟩
    intro i j hij heq
    have hi : ξ i∈ball (ξ i) (4*(15*ρ/16)) := mem_ball_self (by linarith)
    have hj : ξ i∈ball (ξ j) (4*(15*ρ/16)) := by simpa only [heq] using hi
    exact Set.disjoint_left.mp (hsepp ξ hξ i j hij) hi hj
  obtain ⟨H,Cg,PR,hH,hCg,hPR,hRadius⟩ := original_radius_backgrounds_for_selected_family
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk (by linarith) hρ hK hsub hinside hsep
  obtain ⟨PO,hPO,hOrd⟩ := actual_family_ordinary_parameter_poisson (ρ:=15*ρ/16)
    (Cg:=Cgp) (Cr:=Cgp) (η:=η) (C:=Ccorr)
    hΩ hb hgraph hJ hk₀ hk hHp hKp hsubp hχ1 hnear
  obtain ⟨PJ,_hPJ,hJoint⟩ := actual_correction_joint_field_C1
    (ρ:=15*ρ/16) (Cg:=Cgp) (Cr:=Cgp) (C₀:=Ccorr) (r₀:=15*ρ/16)
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρg hHp hCgp.le hCgp.le hKp hsubp hinsidep hsepp
    hσ hσ2 hη hη1 hηm hχb hχ hnear hCcorr hρg
  obtain ⟨PM,_hPM,hMoving⟩ := actual_correction_moving_gradients
    (ρ:=15*ρ/16) (Cg:=Cgp) (Cr:=Cgp) (η:=η) (C:=Ccorr)
    hΩ hb hgraph hJ hk₀ hk hHp hKp hsubp hχ1 hnear
  obtain ⟨Udata,PD,Cd,hUdata,hKUdata,_hUad,hPD,hCd,hData⟩ := actual_original_coordinate_transport_data
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk (by linarith) hσ.le hσ2 hη hη1 hηm hK hρ hρ hinside hsep
    hχ1 hnear hχb hχcut hζabs hone hcut
  obtain ⟨PB,Cbound,hPB,hCbound,hPoint⟩ := actual_correction_transport_pointwise_bounds
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg.le hCg.le hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hχone hχcut hM hCcorr.le hCd.le hζ hone hcut
  refine ⟨H,Cg,Hp,Cgp,max (max PN (max PR (max PO (max PD PB)))) (max PJ PM),M,Ccorr,Cbound,hH,hCg,hHp,hCgp,
    hPN.trans_le ((le_max_left _ _).trans (le_max_left _ _)),hM,hCcorr,hCbound,?_⟩
  intro p hp
  have hpJ : PJ≤p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpM : PM≤p := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
  replace hp : max PN (max PR (max PO (max PD PB)))≤p := (le_max_left _ _).trans hp
  have hpN : PN≤p := (le_max_left _ _).trans hp
  have hpR : PR≤p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpO : PO≤p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hpD : PD≤p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp)))
  have hpB : PB≤p := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp)))
  obtain ⟨dp,hdp,hdk,hdx,htube,zp,cp,hzp,hcp,hsmallp,hwp,hAmbient⟩ := hFamily p hpN
  choose wp hwpφ hwpψ hwpc using hwp
  let inc : K→Kplus := fun ξ => ⟨ξ,interior_subset (hKKp ξ.property)⟩
  let lift : Icc k₀ k₁×K→Icc k₀ k₁×Kplus := fun t => (t.1,inc t.2)
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  have hlift : Continuous lift := continuous_fst.prodMk (hinc.comp continuous_snd)
  obtain ⟨d,hdp0,hdk0,hdx0,htube0,hident,hTransfer⟩ := hRadius p hpR (15*ρ/16) Hp Cgp Cgp Kplus
    (fun t => dp (lift t)) (fun t => hdp (lift t)) (fun t => hdk (lift t))
    (fun t => hdx (lift t)) (fun t => (htube (lift t)).le)
  choose a haφ haψ hac using (fun t => hTransfer χ η Ccorr t (wp (lift t)))
  have ha (t : Icc k₀ k₁×K) : (a t).φ=closedDatumExtension (zp (lift t)).1 ∧
      (a t).ψ=closedDatumExtension (zp (lift t)).2 ∧ (a t).c=cp (lift t) :=
    ⟨(haφ t).trans (hwpφ (lift t)),(haψ t).trans (hwpψ (lift t)),(hac t).trans (hwpc (lift t))⟩
  have hidentAll (t:Icc k₀ k₁×K) (β:Kplus) (he:(β:Fin N→E)=t.2) :
      (d t).z=(dp (t.1,β)).z ∧ EqOn (d t).sumU (dp (t.1,β)).sumU (closure Ω) ∧
        EqOn (d t).sumV (dp (t.1,β)).sumV (closure Ω) := by
    have heβ : β=inc t.2 := Subtype.ext he
    subst β
    exact ⟨(hident t).1,(hident t).2.1,(hident t).2.2.1⟩
  refine ⟨dp,hdp,hdk,hdx,htube,wp,d,hdp0,hdk0,hdx0,htube0,hidentAll,
    fun t => zp (lift t),fun t => cp (lift t),
    hzp.comp hlift,hcp.comp hlift,fun t => hsmallp (lift t),a,ha,?_⟩
  intro κ
  obtain ⟨Za,hZa,hZaC,hZaAt⟩ := hAmbient κ
  obtain ⟨B,Q,SU,SV,hB,hQ,hSU,hSV,hvalues,hOrdAt⟩ :=
    hOrd p hpO dp hdp hdk hdx (fun t => (htube t).le) wp κ
  obtain ⟨hp1,hq1,Zm,RU,RV,hZm,hUnique,hSpec,hEstimate⟩ := hData p κ hpD κ.property
  have hZaActual (ξ : Kplus) : Za ξ =
      ((closedContinuousDatum hb (wp (κ,ξ)).φ (wp (κ,ξ)).hφ.continuousOn,
        closedContinuousDatum hb (wp (κ,ξ)).ψ (wp (κ,ξ)).hψ.continuousOn),(wp (κ,ξ)).c) := by
    rw [hZa ξ]
    apply Prod.ext
    · apply Prod.ext
      · ext x
        simp only [closedContinuousDatum_apply,hwpφ (κ,ξ),closedDatumExtension_apply _ x x.property]
      · ext x
        simp only [closedContinuousDatum_apply,hwpψ (κ,ξ),closedDatumExtension_apply _ x x.property]
    · exact (hwpc (κ,ξ)).symm
  have hJointHere := hJoint p hpJ dp hdp hdk hdx (fun t => (htube t).le) wp κ Za hZaActual hZaC
  have hMovingHere := hMoving p hpM dp hdp hdk hdx (fun t => (htube t).le) wp κ Za hZaActual hZaC
  have hwpZa (β:Kplus) : (wp (κ,β)).φ=closedDatumExtension (Za β).1.1 ∧
      (wp (κ,β)).ψ=closedDatumExtension (Za β).1.2 ∧ (wp (κ,β)).c=(Za β).2 := by
    rw [hZa β]
    exact ⟨hwpφ (κ,β),hwpψ (κ,β),hwpc (κ,β)⟩
  refine ⟨Za,fun ξ => hZa (inc ξ),hZaC,hZaAt,hwpZa,
    (fun ξ x hx hf => hJointHere ((ξ:Fin N→E),x) (hKKp ξ.property) hx hf),
    (fun ξ => hMovingHere (inc ξ) (hKKp ξ.property)),?_⟩
  intro ξ i k
  let ξp : Kplus := inc ξ
  have hξp : (ξp:Fin N→E)∈interior Kplus := hKKp ξ.property
  have hξU : (ξp:Fin N→E)∈Udata := hKUdata ξ.property
  have hOrdHere := hOrdAt Za hZaActual hZaC ξp hξp (configurationCoordinateDirection i k)
  have hZaw (β : Kplus) : (wp (κ,β)).φ=closedDatumExtension (Za β).1.1 ∧
      (wp (κ,β)).ψ=closedDatumExtension (Za β).1.2 ∧ (wp (κ,β)).c=(Za β).2 := by
    rw [hZa β]
    exact ⟨hwpφ (κ,β),hwpψ (κ,β),hwpc (κ,β)⟩
  obtain ⟨hDZ,hDB,hDQ,hDSU,hDSV,hPu,hPv⟩ := hOrdHere
  obtain ⟨D,hDw,hDdw,_hDc,hDdc,hDZm,hDRU,hDRV⟩ :=
    construct_actual_transport_differential_data (d (κ,ξ)) (fun β => dp (κ,β))
      (fun β => by rw [hdp,hdp0]) (fun β => by rw [hdk,hdk0]) (fun β => hdx (κ,β))
      (fun β => by simpa only [hdk0] using (htube (κ,β)).le)
      (fun β => wp (κ,β)) (a (κ,ξ)) ξp
      ((show (ξp:Fin N→E)=ξ from rfl).trans (hdx0 (κ,ξ)).symm) hξp
      (hident (κ,ξ)).1.symm (hident (κ,ξ)).2.1.symm (hident (κ,ξ)).2.2.1.symm
      (haφ (κ,ξ)).symm (haψ (κ,ξ)).symm (hac (κ,ξ)).symm
      Za hZaw B Q SU SV hvalues Zm RU RV hUdata hξU
      (by simpa only [hdp0,hdk0] using (fun β hβ => (hUnique β hβ).2.2.2))
      (by simpa only [hdp0,hdk0] using (fun β hβ => (hSpec β hβ).1))
      i k hDZ hDB hDQ hDSU hDSV hPu hPv
  refine ⟨D,hDw,hDdw,hDdc,?_⟩
  have hwD : ‖D.w 0‖ ≤ M*(Real.exp (-((d (κ,ξ)).p*concentrationRate (d (κ,ξ)).κ)))^η := by
    rw [hDw]
    simpa only [zero_smul,add_zero,hZa ξp,hdp0,hdk0] using hsmallp (κ,ξp)
  have hcD := (a (κ,ξ)).multiplierSmall
  have hdataD : TransportData.Estimates hΩ hb hgraph (d (κ,ξ)).p (d (κ,ξ)).κ
      (d (κ,ξ)).hp (d (κ,ξ)).hq D.Z D.RU D.RV ζ (d (κ,ξ)).ξ
      (configurationCoordinateDirection i k) χ m σ η Cd := by
    simpa only [hDZm,hDRU,hDRV,hdp0,hdk0,hdx0] using (hEstimate ξ ξ.property i k).1
  have hBound := hPoint (d (κ,ξ)) (by simpa only [hdp0] using hpB) Ccorr (a (κ,ξ)) i k D hwD hcD hdataD
  simpa only [hdp0,hdk0,hdx0] using hBound

end PlanarArxiv.Construction
