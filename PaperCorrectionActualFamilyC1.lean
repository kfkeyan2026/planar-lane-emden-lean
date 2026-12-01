import CorrectionActualFamilyC1
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperCorrectionActualFamilyCoefficients
import PaperCorrectionActualPreconditionedInverse
import PaperCorrectionActualFixedPoint
import PaperCorrectionFixedPointRealization
import CorrectionSubtypeBranch
import PaperNonlinearSameBranchBackground

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual small fixed points on the canonical matching family acquire C1
centre dependence. The same original corrections and multipliers are kept;
background regularity, the zero equation and invertibility are all derived. -/
theorem actual_selected_family_contDiffOn {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ ρ H Cg Cr m l u σ η M D : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2+σ < m)
    (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations N Ω)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1)
    (hηm : η ≤ m-2-σ) (hM : 0 < M)
    {χ : ℝ → ℝ} (hχb : ∀ s, |χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1)
    (hone : ∀ s, 0 ≤ s → s ≤ ρ → χ s = 1)
    (hcut : ∀ s, 3*ρ ≤ s → χ s = 0) :
    ∃ P : ℝ, 0 < P ∧ ∀ p ≥ P,
    ∀ d : (Icc k₀ k₁ × K) → ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
    (∀ t, (d t).p = p) → (∀ t, (d t).κ = t.1) → (∀ t, (d t).ξ = t.2) →
    (∀ t, ‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
      (fun x y => canonicalGreen hΩ hb hgraph (x,y)) t.2‖ ≤ 1) →
    ∀ z : (Icc k₀ k₁ × K) → (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ),
    ∀ c : (Icc k₀ k₁ × K) → (Fin N × Fin 2 → ℝ),
    Continuous z → Continuous c →
    (∀ t, ‖z t‖ ≤ M*(Real.exp (-(p*concentrationRate t.1)))^η) →
    (∀ t, (∑ i,|c t i|) ≤ D*(Real.exp (-(p*concentrationRate t.1)))^η/p) →
    (∀ t, let F := -(d t).closedResidual + closedNonlinearPair hb
              (d t).p ((d t).κ*(d t).p) (d t).hp (d t).hq (d t).closedV (d t).closedU (z t)
      (d t).Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension (z t).1) (closedDatumExtension (z t).2) (c t)) →
    ∀ κ : Icc k₀ k₁,
    ∃ Z : (Fin N → E) → ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ),
      (∀ ξ : K, Z ξ = (z (κ,ξ),c (κ,ξ))) ∧ ContDiffOn ℝ 1 Z (interior K) := by
  classical
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨G,_hcompact,hG⟩ := exists_compact_dirichlet_operator_graph hΩ hb hgraph
  obtain ⟨P₀,hP₀,hcoeff⟩ := actual_family_coefficients_contDiffOn hΩ hb hgraph hJ hk₀ hk hH
    hK hsub (hχ.of_le (by norm_num)) hnear G hG
  obtain ⟨P₁,hP₁,hback⟩ := actual_same_branch_background_continuous hΩ hb hgraph hJ hk₀ hk hH hK hsub
  obtain ⟨P₂,hP₂,hinv⟩ := actual_preconditioned_augmented_inverse hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm
    hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 (by linarith) hM hχb hχ hnear hone hcut G hG
  let P := max P₀ (max P₁ (max P₂ (2+2/k₀)))
  refine ⟨P,hP₀.trans_le (le_max_left _ _),?_⟩
  intro p hp d hdp hdk hdx htube z c hz hc hsmall hcoef hs κ
  have hp₀ : P₀ ≤ p := (le_max_left _ _).trans hp
  have hp₁ : P₁ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hp₂ : P₂ ≤ p := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hlarge : 2+2/k₀ ≤ p := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hpp : 1 < p := by have := div_pos (by norm_num : (0:ℝ)<2) hk₀; linarith
  have hqp : 1 < (κ:ℝ)*p := by
    have hh : 2/k₀ < p := by linarith
    have hh' := (div_lt_iff₀ hk₀).mp hh
    have hh'' := mul_le_mul_of_nonneg_right κ.property.1 (by linarith : 0 ≤ p)
    nlinarith
  obtain ⟨B,Q,FU,FV,hB,hQ,_hFU,_hFV,_hBG,he⟩ := hcoeff p hp₀ d hdp hdk hdx htube κ
  obtain ⟨hBU,hBV,_hR⟩ := hback p hp₁ d hdp hdk hdx htube
  let a : K → ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ) :=
    fun ξ => (((d (κ,ξ)).closedU,(d (κ,ξ)).closedV)+z (κ,ξ),c (κ,ξ))
  have ha : Continuous a :=
    ((hBU.prodMk hBV).add hz).prodMk hc |>.comp (continuous_const.prodMk continuous_id)
  have hQd (ξ : K) : Q ξ = fun i => closedContinuousDatum hb ((d (κ,ξ)).testingWeight χ i)
      (translationTestingWeight_continuous hχ.continuous _ _ _).continuousOn := by
    funext i
    ext x
    exact (he ξ).2.1 i x
  have haZero (ξ : K) : bcfAugmentedMap p (κ*p) hpp hqp G (closedIntegralCLM hΩ hb)
      (B ξ) (Q ξ) (a ξ) = 0 := by
    let t : Icc k₀ k₁ × K := (κ,ξ)
    have hsmall' : ‖(z t).1‖+‖(z t).2‖ ≤ max (2*M) D *
        (Real.exp (-((d t).p*concentrationRate (d t).κ)))^η := by
      have h0 : 0 ≤ (Real.exp (-(p*concentrationRate t.1)))^η := Real.rpow_nonneg (Real.exp_pos _).le _
      have hf := norm_fst_le (z t)
      have hv := norm_snd_le (z t)
      rw [hdp,hdk]
      calc
        _ ≤ 2*‖z t‖ := by linarith
        _ ≤ (2*M)*(Real.exp (-(p*concentrationRate t.1)))^η := by nlinarith [hsmall t]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    have hc' : (∑ i,|c t i|) ≤ max (2*M) D *
        (Real.exp (-((d t).p*concentrationRate (d t).κ)))^η/(d t).p := by
      rw [hdp,hdk]
      exact (hcoef t).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Real.exp_pos _).le _))
        (by linarith))
    obtain ⟨w,hwU,hwV,hwc⟩ := actual_fixed_point_correction_realization (d t) hχ.continuous
      (z t) (c t) hsmall' hc' (hs t)
    have hw : (closedContinuousDatum hb w.φ w.hφ.continuousOn,
        closedContinuousDatum hb w.ψ w.hψ.continuousOn) = z t := by
      apply Prod.ext
      · ext x
        exact (congrFun hwU x).trans (closedDatumExtension_apply _ x x.property)
      · ext x
        exact (congrFun hwV x).trans (closedDatumExtension_apply _ x x.property)
    have hh := actual_correction_augmented_zero (d t) w G hG (Q ξ) ((he ξ).2.1)
    dsimp only at hh
    rw [hw,hwc] at hh
    rw [(he ξ).1]
    simpa only [hdp,hdk,a,t] using hh
  have haInv (ξ : K) : (bcfAugmentedDerivative p (κ*p) hpp hqp G
      (closedIntegralCLM hΩ hb) (Q ξ) (a ξ).1).IsInvertible := by
    have hh := hinv (d (κ,ξ)) (by simpa only [hdp] using hp₂) (z (κ,ξ))
      (by simpa only [hdp,hdk] using hsmall (κ,ξ))
    rw [hQd]
    simpa only [hdp,hdk,a] using hh
  obtain ⟨A,hA,hAc⟩ := subtype_bcf_branch_contDiffOn K p (κ*p) hpp hqp G
    (closedIntegralCLM hΩ hb) B Q a hB hQ ha haZero haInv
  refine ⟨fun ξ => ((A ξ).1-B ξ,(A ξ).2),?_,(hAc.fst.sub hB).prodMk hAc.snd⟩
  intro ξ
  dsimp only
  rw [hA,(he ξ).1]
  change ((((d (κ,ξ)).closedU,(d (κ,ξ)).closedV)+z (κ,ξ)-
    ((d (κ,ξ)).closedU,(d (κ,ξ)).closedV)),c (κ,ξ)) = _
  rw [add_sub_cancel_left]

end PlanarArxiv.Construction
