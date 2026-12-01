import TubeModulationGramEquiv
import TubeModulationTestingBCF
import PaperTubeModulationActualTestingL1
import PaperTubeModulationActualScaleRatios
import LinearDirichletData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeModulation
open Matching MatchingGreen ProjectionCell ProjectedLinear
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual BCF testing family supplies its ordinary coordinate
derivative and the physical scaled L1 estimate, on the same matching
family. Scale comparability and C1 regularity are derived internally. -/
theorem actual_scaled_testing_bcf_derivative {n : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {K : Set (Fin n → E)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations n Ω)
    {χ : ℝ → ℝ} {ρ : ℝ} (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠs in 𝓝 (0 : ℝ),χ s=1)
    (hχb : ∀s,|χ s| ≤ 1) (hcut : ∀s,2*ρ ≤ s → χ s=0) :
    ∃P C : ℝ,1 < P ∧ 0 < C ∧ ∀p κ : ℝ,P ≤ p → κ∈Icc k₀ k₁ →
      ∀z : (Fin n → E) → Fin n → ℝ×ℝ,∀S : Set (Fin n → E),
      Convex ℝ S → S⊆K →
      (∀ξ∈S,∀ᶠβ in 𝓝 ξ,
        ‖z β-leadingConfiguration κ (canonicalRobin hΩ hb hg)
          (fun x q=>canonicalGreen hΩ hb hg (x,q)) β‖ ≤ 1 ∧
        matchingSystem p κ (canonicalRobin hΩ hb hg)
          (fun x q=>canonicalGreen hΩ hb hg (x,q)) β (z β)=0) →
      ∃Q : (Fin n → E) → (Fin n×Fin 2) → closure Ω →ᵇ ℝ,
      (∀ξ∈S,ContDiffAt ℝ 1 Q ξ) ∧
      (∀β μ x,Q β μ x=translationTestingWeight χ
        (Real.exp (-physicalMatchingL p κ z μ.1 β)) (β μ.1) μ.2 x) ∧
      ∀ξ₀∈S,∀ξ∈S,∀i : Fin n,∀k : Fin 2,∀μ : Fin n×Fin 2,
      (∀x : closure Ω,(fderiv ℝ Q ξ (configurationCoordinateDirection i k)) μ x=
        deriv (fun t : ℝ => translationTestingWeight χ
          (Real.exp (-physicalMatchingL p κ z μ.1 (ξ+t • configurationCoordinateDirection i k)))
          ((ξ+t • configurationCoordinateDirection i k) μ.1) μ.2 x) 0) ∧
      (∫x in Ω,|closedDatumExtension
        ((fderiv ℝ Q ξ ((p*Real.exp (-physicalMatchingL p κ z i ξ₀)) •
          configurationCoordinateDirection i k)) μ) x|) ≤ C*p := by
  classical
  obtain ⟨P₁,C₁,hP₁,hC₁,hordinary⟩ := uniform_actual_testing_coordinate_L1
    hΩ hb hg hJ hk₀ hk hK hsub hχ hnear hχb hcut
  obtain ⟨P₂,H,M,_hP₂,hH,_hM,hratios⟩ :=
    actual_matching_scale_ratios hΩ hb hg hJ hk₀ hk hK hsub
  refine ⟨max P₁ P₂,C₁*(Real.exp H+Real.exp (2*H)),
    hP₁.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ hp hκ z S hS hSK hz
  have hp₁ : P₁ ≤ p := (le_max_left _ _).trans hp
  have hp₂ : P₂ ≤ p := (le_max_right _ _).trans hp
  have hp0 : 0 < p := (by linarith [hP₁] : 0 < P₁).trans_le hp₁
  obtain ⟨hreg,hratio,_hclose⟩ := hratios p κ hp₂ hκ z S hS hSK hz
  obtain ⟨Q,hQ,hQv⟩ := actual_testing_bcf_pointwise_C1 hb.isCompact_closure hχ hnear
    p κ z (fun ξ hξ=>(hreg ξ hξ).2.1)
  refine ⟨Q,hQ,hQv,?_⟩
  intro ξ₀ hξ₀ ξ hξ i k μ
  have hD := fun x : closure Ω => testing_bcf_coordinate_fderiv_eq p κ z Q
    ((hQ ξ hξ).differentiableAt (by norm_num))
    (Filter.Eventually.of_forall hQv) i k μ x
  refine ⟨hD,?_⟩
  let δ₀ := Real.exp (-physicalMatchingL p κ z i ξ₀)
  let δ := Real.exp (-physicalMatchingL p κ z μ.1 ξ)
  let qdot : E → ℝ := fun x=>deriv (fun t : ℝ => translationTestingWeight χ
    (Real.exp (-physicalMatchingL p κ z μ.1 (ξ+t • configurationCoordinateDirection i k)))
    ((ξ+t • configurationCoordinateDirection i k) μ.1) μ.2 x) 0
  have hδ₀ : 0 < δ₀ := Real.exp_pos _
  have hδ : 0 < δ := Real.exp_pos _
  have heq : EqOn (closedDatumExtension ((fderiv ℝ Q ξ
      ((p*δ₀) • configurationCoordinateDirection i k)) μ)) (fun x=>(p*δ₀)*qdot x) Ω := by
    intro x hx
    rw [closedDatumExtension_apply _ x (subset_closure hx)]
    simp only [map_smul,Pi.smul_apply,BoundedContinuousFunction.smul_apply,smul_eq_mul]
    rw [hD ⟨x,subset_closure hx⟩]
  have hint : (∫x in Ω,|closedDatumExtension ((fderiv ℝ Q ξ
      ((p*δ₀) • configurationCoordinateDirection i k)) μ) x|)=
      (p*δ₀)*(∫x in Ω,|qdot x|) := by
    calc
      _ = ∫x in Ω,|(p*δ₀)*qdot x| := integral_congr_ae
        ((ae_restrict_mem₀ hΩ.measurableSet.nullMeasurableSet).mono
          (fun x hx=>congrArg abs (heq hx)))
      _ = _ := by
        simp only [abs_mul,abs_of_pos hp0,abs_of_pos hδ₀]
        rw [integral_const_mul]
  rw [hint]
  have hqbound := (hordinary p κ hp₁ hκ z ξ (hSK hξ) (hz ξ hξ) i μ.1 k μ.2).2.2 Ω
  change (∫x in Ω,|qdot x|) ≤ C₁*(1+(if i=μ.1 then δ⁻¹ else 0)) at hqbound
  have hδ₀H : δ₀ ≤ Real.exp H := by
    apply Real.exp_le_exp.mpr
    have hel : |(z ξ₀ i).1| ≤ H :=
      (norm_fst_le _).trans ((norm_le_pi_norm _ i).trans (hreg ξ₀ hξ₀).1)
    have hrate : 0 ≤ concentrationRate κ := (concentrationRate_compact_bounds hk₀ hκ).1.le.trans
      (concentrationRate_compact_bounds hk₀ hκ).2.1
    dsimp only [physicalMatchingL]
    linarith [(abs_le.mp hel).1,mul_nonneg hp0.le hrate]
  have hscale : δ₀*(1+(if i=μ.1 then δ⁻¹ else 0)) ≤ Real.exp H+Real.exp (2*H) := by
    split_ifs
    · have hh : δ₀*δ⁻¹ ≤ Real.exp (2*H) := by
        simpa only [div_eq_mul_inv] using hratio ξ hξ ξ₀ hξ₀ μ.1 i
      nlinarith
    · simp only [add_zero,mul_one]
      linarith [Real.exp_pos (2*H)]
  have hh := mul_le_mul_of_nonneg_left hqbound (mul_nonneg hp0.le hδ₀.le)
  have hs := mul_le_mul_of_nonneg_left hscale (mul_nonneg hp0.le hC₁.le)
  nlinarith

end PlanarArxiv.Construction
