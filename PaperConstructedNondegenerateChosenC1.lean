import ConstructedNondegenerateMatrix
import ConstructedNondegenerateChosenC1
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperContinuousDirichletRegularity
import PaperUniqueReducedZeroFamilyAPI
import PaperCorrectionActualFamilyC1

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
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell
  ProjectionBoundaryRegularity.ClassicalBridge ReducedC1 ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The already chosen actual reduced family has its own ambient C1 correction
and multiplier representative. The norm bound follows from its actual PDE
record, and the genuine sharp inverse supplies the nonlinear Jacobian inverse.
No new family, target parameter regularity, or tangent equation is selected. -/
theorem chosen_reduced_family_correction_contDiffOn {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ ρ H Cg m l u σ η Ccorr C:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2+σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCc:0<Ccorr)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0<σ) (hσ2:σ≤2) (hη:0<η) (hη1:η<1) (hηm : η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s|≤1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone : ∀ s, 0 ≤ s → s ≤ ρ → χ s = 1) (hcut : ∀ s, 3*ρ ≤ s → χ s = 0) :
    ∃P:ℝ,0<P ∧∀p≥P,
    ∀A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K,
    ∀κ:Icc k₀ k₁,
    ∃Z:(Fin N→E)→((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin N×Fin 2→ℝ),
      (∀ξ:K,Z ξ=(A.z (κ,ξ),A.c (κ,ξ))) ∧ ContDiffOn ℝ 1 Z (interior K) := by
  classical
  let :CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨G,_hcompact,hG⟩:=exists_compact_dirichlet_operator_graph hΩ hb hg
  obtain ⟨P₀,hP₀,hcoeff⟩:=actual_family_coefficients_contDiffOn hΩ hb hg hJ hk₀ hk hH
    hK hsub (hχ.of_le (by norm_num)) hnear G hG
  obtain ⟨P₁,_hP₁,hback⟩:=actual_same_branch_background_continuous hΩ hb hg hJ hk₀ hk hH hK hsub
  obtain ⟨P₂,_hP₂,hinv⟩:=actual_preconditioned_augmented_inverse (M:=Ccorr)
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCg hK hinside hsep
    hσ hσ2 hη hη1 (by linarith) hCc hχb hχ hnear hone hcut G hG
  refine ⟨max P₀ (max P₁ (max P₂ (2+2/k₀))),hP₀.trans_le (le_max_left _ _),?_⟩
  intro p hp A κ
  have hp₀:P₀≤p:=(le_max_left _ _).trans hp
  have hp₁:P₁≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hp₂:P₂≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hlarge:2+2/k₀≤p:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hp1:1<p:=by have := div_pos (by norm_num : (0:ℝ)<2) hk₀; linarith
  have hq1:1<(κ:ℝ)*p:=by
    have hh:2/k₀<p:=by linarith
    have hh':=(div_lt_iff₀ hk₀).mp hh
    have hh'':=mul_le_mul_of_nonneg_right κ.property.1 (by linarith : 0≤p)
    nlinarith
  obtain ⟨B,Q,FU,FV,hB,hQ,_hFU,_hFV,_hBG,he⟩:=hcoeff p hp₀ A.d A.hdp A.hdk A.hdx (fun t=>(A.htube t).le) κ
  obtain ⟨hBU,hBV,_hR⟩:=hback p hp₁ A.d A.hdp A.hdk A.hdx (fun t=>(A.htube t).le)
  let W:K→((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin N×Fin 2→ℝ):=
    fun ξ=>(((A.d (κ,ξ)).closedU,(A.d (κ,ξ)).closedV)+A.z (κ,ξ),A.c (κ,ξ))
  have hW:Continuous W:=((hBU.prodMk hBV).add A.hz).prodMk A.hc |>.comp
    (continuous_const.prodMk continuous_id)
  have hzsmall (t:Icc k₀ k₁×K):‖A.z t‖≤Ccorr*(Real.exp (-((A.d t).p*concentrationRate (A.d t).κ)))^η:=by
    have hs:‖(A.z t).1‖+‖(A.z t).2‖≤Ccorr*(Real.exp (-((A.d t).p*concentrationRate (A.d t).κ)))^η:=by
      have hh:=(A.a t).small
      rw [(A.ha t).1,(A.ha t).2.1,closedDatum_starGauge_one hb,closedDatum_starGauge_one hb] at hh
      exact hh
    change max ‖(A.z t).1‖ ‖(A.z t).2‖ ≤ _
    exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))).trans hs
  have hQd (ξ:K):Q ξ=fun i=>closedContinuousDatum hb ((A.d (κ,ξ)).testingWeight χ i)
      (translationTestingWeight_continuous hχ.continuous _ _ _).continuousOn := by
    funext i
    ext x
    exact (he ξ).2.1 i x
  have hz (ξ:K):bcfAugmentedMap p ((κ:ℝ)*p) hp1 hq1 G (closedIntegralCLM hΩ hb)
      (B ξ) (Q ξ) (W ξ)=0 := by
    have hpair:(closedContinuousDatum hb (A.a (κ,ξ)).φ (A.a (κ,ξ)).hφ.continuousOn,
        closedContinuousDatum hb (A.a (κ,ξ)).ψ (A.a (κ,ξ)).hψ.continuousOn)=A.z (κ,ξ):=by
      apply Prod.ext
      · ext x
        change (A.a (κ,ξ)).φ x=(A.z (κ,ξ)).1 x
        rw [(A.ha (κ,ξ)).1,closedDatumExtension_apply _ x x.property]
      · ext x
        change (A.a (κ,ξ)).ψ x=(A.z (κ,ξ)).2 x
        rw [(A.ha (κ,ξ)).2.1,closedDatumExtension_apply _ x x.property]
    have hh:=actual_correction_augmented_zero (A.d (κ,ξ)) (A.a (κ,ξ)) G hG (Q ξ) ((he ξ).2.1)
    dsimp only at hh
    rw [hpair,(A.ha (κ,ξ)).2.2] at hh
    rw [(he ξ).1]
    simpa only [A.hdp,A.hdk,W] using hh
  have hi (ξ:K):(bcfAugmentedDerivative p ((κ:ℝ)*p) hp1 hq1 G
      (closedIntegralCLM hΩ hb) (Q ξ) (W ξ).1).IsInvertible:=by
    have hh:=hinv (A.d (κ,ξ)) (by simpa only [A.hdp] using hp₂) (A.z (κ,ξ)) (hzsmall (κ,ξ))
    rw [hQd]
    simpa only [A.hdp,A.hdk,W] using hh
  obtain ⟨T,hT,hTc⟩:=subtype_bcf_branch_contDiffOn K p ((κ:ℝ)*p) hp1 hq1 G
    (closedIntegralCLM hΩ hb) B Q W hB hQ hW hz hi
  refine ⟨fun ξ=>((T ξ).1-B ξ,(T ξ).2),?_,(hTc.fst.sub hB).prodMk hTc.snd⟩
  intro ξ
  dsimp only
  rw [hT,(he ξ).1]
  change ((((A.d (κ,ξ)).closedU,(A.d (κ,ξ)).closedV)+A.z (κ,ξ)-
    ((A.d (κ,ξ)).closedU,(A.d (κ,ξ)).closedV)),A.c (κ,ξ))=_
  rw [add_sub_cancel_left]

end PlanarArxiv.Construction
