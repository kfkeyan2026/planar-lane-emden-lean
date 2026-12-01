import ReducedC1CanonicalStressDerivative
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import ReducedC1ForceConfiguration
import PaperReducedCanonicalGreenSymmetry

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Interval
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower.ReducedC1 ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

def circleStressDifferential {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : ℝ) (A : X → ℝ → E×E) (DA : X → ℝ → X →L[ℝ] E×E) (t : X) : X →L[ℝ] E :=
  nonlinearForceDifferential 1 1 R (fun s θ => ((0,0),A s θ))
    (fun s θ => (ContinuousLinearMap.inr ℝ (ℝ×ℝ) (E×E)).comp (DA s θ)) t

theorem circleStress_configuration_contDiffOn {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {S : Set X} (hS : IsOpen S) (R : ℝ)
    (A : X → ℝ → E×E) (DA : X → ℝ → X →L[ℝ] E×E)
    (hA : ContinuousOn (fun z : X×ℝ => A z.1 z.2) (S ×ˢ Icc (-Real.pi) Real.pi))
    (hDA : ContinuousOn (fun z : X×ℝ => DA z.1 z.2) (S ×ˢ Icc (-Real.pi) Real.pi))
    (hd : ∀ t∈S,∀ θ∈Icc (-Real.pi) Real.pi,HasFDerivAt (fun s => A s θ) (DA t θ) t) :
    ContDiffOn ℝ 1 (fun t => R • ∫ θ in -Real.pi..Real.pi,
      crossStress (A t θ).1 (A t θ).2 (circleNormal θ)) S ∧
    ∀ t∈S,HasFDerivAt (fun s => R • ∫ θ in -Real.pi..Real.pi,
      crossStress (A s θ).1 (A s θ).2 (circleNormal θ))
      (circleStressDifferential R A DA t) t := by
  let F : X → ℝ → ForceCircleJet := fun t θ => ((0,0),A t θ)
  let DF := fun t θ => (ContinuousLinearMap.inr ℝ (ℝ×ℝ) (E×E)).comp (DA t θ)
  let J := fun t θ => forceJetMap 1 1 (F t θ,circleNormal θ)
  let DJ := fun t θ => forceJetParameterDerivative 1 1 (F t θ) (DF t θ) (circleNormal θ)
  have hF : ContinuousOn (fun z : X×ℝ => F z.1 z.2) (S ×ˢ Icc (-Real.pi) Real.pi) :=
    continuousOn_const.prodMk hA
  have hDF : ContinuousOn (fun z : X×ℝ => DF z.1 z.2) (S ×ˢ Icc (-Real.pi) Real.pi) :=
    continuousOn_const.clm_comp hDA
  have hn : ContinuousOn (fun z : X×ℝ => circleNormal z.2) (S ×ˢ Icc (-Real.pi) Real.pi) :=
    (circleNormal_continuous.comp continuous_snd).continuousOn
  have hJ : ContinuousOn (fun z : X×ℝ => J z.1 z.2) (S ×ˢ Icc (-Real.pi) Real.pi) :=
    (forceJetMap_contDiff_one (by norm_num : (0:ℝ)<1) (by norm_num)).continuous.comp_continuousOn
      (hF.prodMk hn)
  have hDJ : ContinuousOn (fun z : X×ℝ => DJ z.1 z.2) (S ×ˢ Icc (-Real.pi) Real.pi) :=
    forceJetParameterDerivative_continuousOn (by norm_num) (by norm_num) hF hDF hn
  have hdJ t (ht : t∈S) θ (hθ : θ∈Icc (-Real.pi) Real.pi) :
      HasFDerivAt (fun s => J s θ) (DJ t θ) t := by
    apply forceJetMap_parameter_hasFDerivAt (by norm_num) (by norm_num)
    exact (ContinuousLinearMap.inr ℝ (ℝ×ℝ) (E×E)).hasFDerivAt.comp t (hd t ht θ hθ)
  have he t θ : J t θ=crossStress (A t θ).1 (A t θ).2 (circleNormal θ) := by
    norm_num [J,F,forceJetMap]
  constructor
  · have hh := (compact_interval_parameter_frechet_contDiffOn hS
      (by linarith [Real.pi_pos]) J DJ hJ hDJ hdJ).const_smul R
    simpa only [he] using hh
  · intro t ht
    have hh := (compact_interval_parameter_hasFDerivAt hS ht (by linarith [Real.pi_pos])
      J DJ hJ hDJ hdJ).const_smul R
    convert! hh using 1
    · funext s
      simp only [Pi.smul_apply,he]

theorem circleStressDifferential_apply {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : ℝ) (A : ℝ → E×E) (DA : ℝ → X →L[ℝ] E×E)
    (hA : Continuous A) (hDA : Continuous DA) (v : X) :
    circleStressDifferential R (fun _ : X => A) (fun _ : X => DA) 0 v =
      circleStressFirstVariation R (fun θ => (A θ).1) (fun θ => (A θ).2)
        (fun θ => (DA θ v).1) (fun θ => (DA θ v).2) := by
  let F : ℝ → ForceCircleJet := fun θ => ((0,0),A θ)
  let DF := fun θ => (ContinuousLinearMap.inr ℝ (ℝ×ℝ) (E×E)).comp (DA θ)
  have hF : Continuous F := continuous_const.prodMk hA
  have hDF : Continuous DF := continuous_const.clm_comp hDA
  have he := nonlinearForceDifferential_apply (p:=1) (q:=1) (by norm_num) (by norm_num)
    R F DF hF hDF v
  simpa [circleStressDifferential,nonlinearForceDifferential,F,DF,circleEnergyFirstVariation] using he

def canonicalCircleGradientPair {N : ℕ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (ρ cu cv : ℝ) (i : Fin N) (ξ : Fin N → E) (θ : ℝ) : E×E :=
  (DeGiorgi.smoothGradField (fun x => cu*canonicalGreenSum hΩ hb hg ξ x)
      (ξ i+(3*ρ) • circleNormal θ),
   DeGiorgi.smoothGradField (fun x => cv*canonicalGreenSum hΩ hb hg ξ x)
      (ξ i+(3*ρ) • circleNormal θ))

/-- Differentiation of the exact canonical Green stress gives the true
derivative of the manuscript interaction gradient. Geometric identities
are derived from the canonical Green construction at every configuration;
no identity or derivative of the interaction gradient is assumed. -/
theorem canonical_interaction_gradient_C1_from_circle_jets {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {ρ cu cv : ℝ} (hρ : 0<ρ) (hc : cu*cv≠0)
    {U : Set (Fin N → E)} (hU : IsOpen U)
    (hinside : ∀ξ∈U,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈U,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (i : Fin N)
    (DA : (Fin N → E) → ℝ → (Fin N → E) →L[ℝ] E×E)
    (hA : ContinuousOn (fun z : (Fin N → E)×ℝ => canonicalCircleGradientPair hΩ hb hg ρ cu cv i z.1 z.2)
      (U ×ˢ Icc (-Real.pi) Real.pi))
    (hDA : ContinuousOn (fun z : (Fin N → E)×ℝ => DA z.1 z.2) (U ×ˢ Icc (-Real.pi) Real.pi))
    (hd : ∀ξ∈U,∀θ∈Icc (-Real.pi) Real.pi,
      HasFDerivAt (fun β => canonicalCircleGradientPair hΩ hb hg ρ cu cv i β θ) (DA ξ θ) ξ) :
    ContDiffOn ℝ 1 (fun ξ => canonicalInteractionGradient hΩ hb hg ξ i) U ∧
    ∀ξ∈U,HasFDerivAt (fun β => canonicalInteractionGradient hΩ hb hg β i)
      ((cu*cv)⁻¹ • circleStressDifferential (3*ρ)
        (canonicalCircleGradientPair hΩ hb hg ρ cu cv i) DA ξ) ξ ∧
      (cu*cv) • fderiv ℝ (fun β => canonicalInteractionGradient hΩ hb hg β i) ξ =
        circleStressDifferential (3*ρ) (canonicalCircleGradientPair hΩ hb hg ρ cu cv i) DA ξ := by
  let A := canonicalCircleGradientPair hΩ hb hg ρ cu cv i
  let S := fun ξ => (3*ρ) • ∫ θ in -Real.pi..Real.pi,
    crossStress (A ξ θ).1 (A ξ θ).2 (circleNormal θ)
  obtain ⟨hS,hDS⟩ := circleStress_configuration_contDiffOn hU (3*ρ) A DA hA hDA hd
  have he ξ (hξ : ξ∈U) : (cu*cv)⁻¹ • S ξ=canonicalInteractionGradient hΩ hb hg ξ i := by
    change (cu*cv)⁻¹ • circleStressFlux (ξ i) (3*ρ)
      (DeGiorgi.smoothGradField (fun x => cu*canonicalGreenSum hΩ hb hg ξ x))
      (DeGiorgi.smoothGradField (fun x => cv*canonicalGreenSum hΩ hb hg ξ x))=_
    rw [actual_canonical_green_interaction_stress hΩ hb hg hρ ξ (hinside ξ hξ) (hsep ξ hξ),
      smul_smul,inv_mul_cancel₀ hc,one_smul]
  refine ⟨(hS.const_smul (cu*cv)⁻¹).congr (fun ξ hξ => (he ξ hξ).symm),?_⟩
  intro ξ hξ
  have hevent : (fun β => canonicalInteractionGradient hΩ hb hg β i) =ᶠ[𝓝 ξ]
      (fun β => (cu*cv)⁻¹ • S β) := by
    filter_upwards [hU.mem_nhds hξ] with β hβ
    exact (he β hβ).symm
  have hh := ((hDS ξ hξ).const_smul (cu*cv)⁻¹).congr_of_eventuallyEq
    hevent
  refine ⟨hh,?_⟩
  rw [hh.fderiv,smul_smul,mul_inv_cancel₀ hc,one_smul]

end PlanarArxiv.Construction
