import ConstructedNondegenerateMatrix
import ConstructedNondegenerateDifferentialSupply
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperContinuousDirichletRegularity
import PaperConstructedNondegenerateFamilyAPI
import PaperConstructedNondegenerateDifferentialBuilder
import PaperCorrectionActualFamilyParameterPoisson
import PaperTransportOriginalCurveData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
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

/-- All coordinate transport records come from the given C1 reduced
family and its own total tangent. The original transport estimates,
ordinary Poisson equations and moment germs are supplied internally. -/
theorem chosen_family_transport_differential_data {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg σ η Ccorr C:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ ζ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hχcut:∀s,2*ρ ≤ s → χ s=0)
    (hζabs:∀s≥0,|ζ s| ≤ 1)
    (hone:∀s,0 ≤ s → s ≤ 13*ρ/4 → ζ s=1) (hcut:∀s,7*ρ/2 ≤ s → ζ s=0) :
    ∃P Cd:ℝ,0 < P ∧0 < Cd ∧∀p≥P,
    ∀A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K,
    ∀G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ),
    ∀B:NondegenerateActualFamily A G hχ,
    ∀κ:Icc k₀ k₁,∀ξ:K,(ξ:Fin N→E)∈interior K →
    ∃D:(ν:Fin N×Fin 2)→ActualTransportDifferentialData (A.d (κ,ξ)) χ (A.a (κ,ξ)) ν.1 ν.2,
      ∀ν:Fin N×Fin 2,
      (D ν).w=(fun t:ℝ=>(B.Z κ (ξ+t • configurationCoordinateDirection ν.1 ν.2)).1) ∧
      (D ν).dw=(fderiv ℝ (B.Z κ) ξ (configurationCoordinateDirection ν.1 ν.2)).1 ∧
      (D ν).dc=(fderiv ℝ (B.Z κ) ξ (configurationCoordinateDirection ν.1 ν.2)).2 ∧
      ‖(D ν).w 0‖ ≤ Ccorr*(Real.exp (-((A.d (κ,ξ)).p*concentrationRate (A.d (κ,ξ)).κ)))^η ∧
      (∑j,|(A.a (κ,ξ)).c j|) ≤ Ccorr*(Real.exp (-((A.d (κ,ξ)).p*concentrationRate (A.d (κ,ξ)).κ)))^η/(A.d (κ,ξ)).p ∧
      TransportData.Estimates hΩ hb hg (A.d (κ,ξ)).p (A.d (κ,ξ)).κ
        (A.d (κ,ξ)).hp (A.d (κ,ξ)).hq (D ν).Z (D ν).RU (D ν).RV ζ (A.d (κ,ξ)).ξ
        (configurationCoordinateDirection ν.1 ν.2) χ m σ η Cd ∧
      (D ν).DBU+(D ν).dw.1=(fderiv ℝ (B.T κ) ξ (configurationCoordinateDirection ν.1 ν.2)).1.1 ∧
      (D ν).DBV+(D ν).dw.2=(fderiv ℝ (B.T κ) ξ (configurationCoordinateDirection ν.1 ν.2)).1.2 := by
  classical
  have hχ1:ContDiff ℝ 1 χ:=hχ.of_le (by norm_num)
  obtain ⟨PO,hPO,hOrd⟩:=actual_family_ordinary_parameter_poisson
    (ρ:=ρ) (Cg:=Cg) (Cr:=Cg) (η:=η) (C:=Ccorr)
    hΩ hb hg hJ hk₀ hk hH hK hsub hχ1 hnear
  obtain ⟨Udata,PD,Cd,hUdata,hKUdata,_hUad,_hPD,hCd,hData⟩:=actual_original_coordinate_transport_data
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk (by linarith) hσ.le hσ2 hη hη1 hηm hK hρ hρ hinside hsep
    hχ1 hnear hχb hχcut hζabs hone hcut
  refine ⟨max PO PD,Cd,hPO.trans_le (le_max_left _ _),hCd,?_⟩
  intro p hp A G B κ ξ hξ
  have hpO:PO ≤ p:=(le_max_left _ _).trans hp
  have hpD:PD ≤ p:=(le_max_right _ _).trans hp
  obtain ⟨W,Q,SU,SV,hW,hQ,hSU,hSV,hvalues,hOrdAt⟩:=
    hOrd p hpO A.d A.hdp A.hdk A.hdx (fun t=>(A.htube t).le) A.a κ
  obtain ⟨_hp1,_hq1,Zm,RU,RV,_hZm,hUnique,hSpec,hEstimate⟩:=hData p κ hpD κ.property
  have hZaActual (β:K):B.Z κ β=
      ((closedContinuousDatum hb (A.a (κ,β)).φ (A.a (κ,β)).hφ.continuousOn,
        closedContinuousDatum hb (A.a (κ,β)).ψ (A.a (κ,β)).hψ.continuousOn),(A.a (κ,β)).c):=by
    rw [B.correction_eq]
    apply Prod.ext
    · apply Prod.ext
      · ext x
        simp only [closedContinuousDatum_apply,(A.ha (κ,β)).1,closedDatumExtension_apply _ x x.property]
      · ext x
        simp only [closedContinuousDatum_apply,(A.ha (κ,β)).2.1,closedDatumExtension_apply _ x x.property]
    · exact (A.ha (κ,β)).2.2.symm
  have hZa (β:K):(A.a (κ,β)).φ=closedDatumExtension (B.Z κ β).1.1 ∧
      (A.a (κ,β)).ψ=closedDatumExtension (B.Z κ β).1.2 ∧(A.a (κ,β)).c=(B.Z κ β).2:=by
    rw [B.correction_eq]
    exact A.ha (κ,β)
  have hbuild (ν:Fin N×Fin 2):∃D:ActualTransportDifferentialData (A.d (κ,ξ)) χ (A.a (κ,ξ)) ν.1 ν.2,
      D.w=(fun t:ℝ=>(B.Z κ (ξ+t • configurationCoordinateDirection ν.1 ν.2)).1) ∧
      D.dw=(fderiv ℝ (B.Z κ) ξ (configurationCoordinateDirection ν.1 ν.2)).1 ∧
      D.dc=(fderiv ℝ (B.Z κ) ξ (configurationCoordinateDirection ν.1 ν.2)).2 ∧
      D.Z=Zm ∧D.RU=RU ∧D.RV=RV ∧
      D.DBU=(fderiv ℝ W ξ (configurationCoordinateDirection ν.1 ν.2)).1 ∧
      D.DBV=(fderiv ℝ W ξ (configurationCoordinateDirection ν.1 ν.2)).2 := by
    obtain ⟨hDZ,hDB,hDQ,hDSU,hDSV,hPu,hPv⟩:=
      hOrdAt (B.Z κ) hZaActual (B.correction_C1 κ) ξ hξ (configurationCoordinateDirection ν.1 ν.2)
    obtain ⟨D,hw,hdw,_hc,hdc,hZ,hRU,hRV,_hBU,_hBV,hDBU,hDBV⟩:=
      construct_nondegenerate_differential_data_with_background (A.d (κ,ξ)) (fun β=>A.d (κ,β))
        (fun β=>by rw [A.hdp,A.hdp]) (fun β=>by rw [A.hdk,A.hdk]) (fun β=>A.hdx (κ,β))
        (fun β=>by simpa only [A.hdk] using (A.htube (κ,β)).le)
        (fun β=>A.a (κ,β)) (A.a (κ,ξ)) ξ (A.hdx (κ,ξ)).symm hξ rfl
        (fun _ _=>rfl) (fun _ _=>rfl) rfl rfl rfl
        (B.Z κ) hZa W Q SU SV hvalues Zm RU RV hUdata (hKUdata ξ.property)
        (by simpa only [A.hdp,A.hdk] using (fun β hβ=>(hUnique β hβ).2.2.2))
        (by simpa only [A.hdp,A.hdk] using (fun β hβ=>(hSpec β hβ).1))
        ν.1 ν.2 hDZ hDB hDQ hDSU hDSV hPu hPv
    exact ⟨D,hw,hdw,hdc,hZ,hRU,hRV,hDBU,hDBV⟩
  choose D hw hdw hdc hZ hRU hRV hDBU hDBV using hbuild
  refine ⟨D,?_⟩
  intro ν
  have hsmall:‖A.z (κ,ξ)‖ ≤ Ccorr*(Real.exp (-((A.d (κ,ξ)).p*concentrationRate (A.d (κ,ξ)).κ)))^η:=by
    have hs:=(A.a (κ,ξ)).small
    rw [(A.ha (κ,ξ)).1,(A.ha (κ,ξ)).2.1,closedDatum_starGauge_one hb,closedDatum_starGauge_one hb] at hs
    change max ‖(A.z (κ,ξ)).1‖ ‖(A.z (κ,ξ)).2‖ ≤ _
    exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))).trans hs
  refine ⟨hw ν,hdw ν,hdc ν,?_,(A.a (κ,ξ)).multiplierSmall,?_,?_,?_⟩
  · simpa only [hw ν,zero_smul,add_zero,B.correction_eq] using hsmall
  · simpa only [hZ ν,hRU ν,hRV ν,A.hdp,A.hdk,A.hdx] using (hEstimate ξ ξ.property ν.1 ν.2).1
  all_goals
    have hsum:=B.total_pair_fderiv_eq_of_background_eq κ hξ W (fun β=>(hvalues β).1)
      (((hW ξ hξ).contDiffAt (isOpen_interior.mem_nhds hξ)).differentiableAt (by norm_num))
    have hTdiff:=((B.total_C1 κ ξ hξ).contDiffAt (isOpen_interior.mem_nhds hξ)).differentiableAt (by norm_num)
    have hZdiff:=((B.correction_C1 κ ξ hξ).contDiffAt (isOpen_interior.mem_nhds hξ)).differentiableAt (by norm_num)
    have hpair (v:Fin N→E):(fderiv ℝ (B.T κ) ξ v).1=
        fderiv ℝ W ξ v+(fderiv ℝ (B.Z κ) ξ v).1:=by
      have hh:=congrArg (fun L=>L v) hsum
      simpa only [fderiv.fst hTdiff,fderiv.fst hZdiff,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst',add_apply] using hh
  · rw [hDBU ν,hdw ν]
    exact (congrArg Prod.fst (hpair (configurationCoordinateDirection ν.1 ν.2))).symm
  · rw [hDBV ν,hdw ν]
    exact (congrArg Prod.snd (hpair (configurationCoordinateDirection ν.1 ν.2))).symm

end PlanarArxiv.Construction
