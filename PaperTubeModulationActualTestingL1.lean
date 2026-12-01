import TubeModulationGramEquiv
import TubeModulationTestingL1
import PaperRefinedCanonicalMatchingError

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeModulation
open Matching MatchingGreen ProjectionCell ProjectedLinear
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The ordinary fixed-space derivative of the actual matching tests has
the inverse-scale translation term from the manuscript. Both the matching
derivative and the smallness of its scale are proved before applying L1. -/
theorem uniform_actual_testing_coordinate_L1 {n : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {K : Set (Fin n → E)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations n Ω)
    {χ : ℝ → ℝ} {ρ : ℝ} (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠs in 𝓝 (0 : ℝ),χ s=1)
    (hχb : ∀s,|χ s| ≤ 1) (hcut : ∀s,2*ρ ≤ s → χ s=0) :
    ∃P C : ℝ,1 < P ∧ 0 < C ∧ ∀p κ : ℝ,P ≤ p → κ∈Icc k₀ k₁ →
      ∀z : (Fin n → E) → Fin n → ℝ×ℝ,∀ξ∈K,
      (∀ᶠβ in 𝓝 ξ,
        ‖z β-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
          (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β‖ ≤ 1 ∧
        matchingSystem p κ (canonicalRobin hΩ hb hgraph)
          (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β (z β)=0) →
      ∀i j : Fin n,∀k h : Fin 2,
      let Qdot := fun x : E => deriv (fun t : ℝ => translationTestingWeight χ
        (Real.exp (-physicalMatchingL p κ z j (ξ+t • configurationCoordinateDirection i k)))
        ((ξ+t • configurationCoordinateDirection i k) j) h x) 0
      (∀x,HasDerivAt (fun t : ℝ => translationTestingWeight χ
        (Real.exp (-physicalMatchingL p κ z j (ξ+t • configurationCoordinateDirection i k)))
        ((ξ+t • configurationCoordinateDirection i k) j) h x) (Qdot x) 0) ∧
      Integrable Qdot ∧ ∀S : Set E,(∫x in S,|Qdot x|) ≤
        C*(1+(if i=j then (Real.exp (-physicalMatchingL p κ z j ξ))⁻¹ else 0)) := by
  classical
  obtain ⟨P₁,A,_hP₁,_hA,hc⟩ :=
    uniform_actual_matching_error_first_jet hΩ hb hgraph hk₀ hk hK hsub
  obtain ⟨P₂,H,M,V,_hP₂,hH,_hM,hV,hjets⟩ :=
    uniform_actual_matching_jet_bounds hΩ hb hgraph hJ hk₀ hk hK hsub
  obtain ⟨C,hC,hL1⟩ := testing_weight_coordinate_derivative_L1 hχ hnear hχb hcut
  let lam0 := k₀/(2*(1+k₁))
  have hlam : 0 < lam0 := by
    have hk₁ : 0 < k₁ := hk₀.trans_le hk
    dsimp [lam0]
    positivity
  refine ⟨max 2 (max P₁ (max P₂ (H/lam0))),C*(V+1),
    (by norm_num : (1:ℝ)<2).trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ hp hκ z ξ hξ hz i j k h Qdot
  have hp2 : 2 ≤ p := (le_max_left _ _).trans hp
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp2
  have hp₁ : P₁ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hp₂ : P₂ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hp))
  have hpH : H/lam0 ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hp))
  have hzc := (hc p κ hp₁ hκ z ξ hξ hz).1
  obtain ⟨hzH,_hzD,hLS⟩ := hjets p κ hp₂ hκ z ξ hξ hz
  have hell : |(z ξ j).1| ≤ H := (norm_fst_le _).trans ((norm_le_pi_norm _ j).trans hzH)
  have hrate : lam0 ≤ concentrationRate κ := (concentrationRate_compact_bounds hk₀ hκ).2.1
  have hL0 : 0 ≤ physicalMatchingL p κ z j ξ := by
    have hpl : H ≤ p*lam0 := (div_le_iff₀ hlam).mp hpH
    have hll := (abs_le.mp hell).1
    dsimp only [physicalMatchingL]
    nlinarith [mul_le_mul_of_nonneg_left hrate hp0.le]
  have hcoord : ContDiffAt ℝ 1 (fun β => (z β j).1) ξ := ((contDiffAt_pi.mp hzc) j).fst
  have hLd : DifferentiableAt ℝ (physicalMatchingL p κ z j) ξ :=
    (hcoord.differentiableAt (by norm_num)).const_add (p*concentrationRate κ)
  have hLD : ‖fderiv ℝ (physicalMatchingL p κ z j) ξ‖ ≤ V := by
    have hn : 0 ≤ p^2*‖fderiv ℝ (physicalMatchingS p κ z j) ξ‖ := by positivity
    exact (le_add_of_nonneg_right hn).trans (hLS j).2
  have hv : |fderiv ℝ (physicalMatchingL p κ z j) ξ (configurationCoordinateDirection i k)| ≤ V := by
    calc
      _ ≤ ‖fderiv ℝ (physicalMatchingL p κ z j) ξ‖*‖configurationCoordinateDirection i k‖ :=
        (fderiv ℝ (physicalMatchingL p κ z j) ξ).le_opNorm _
      _ ≤ V := by simpa only [configurationCoordinateDirection_norm,mul_one] using hLD
  obtain ⟨hd,hi,hbnd⟩ := hL1 n (physicalMatchingL p κ z j) _ ξ hLd.hasFDerivAt hL0 i j k h
  refine ⟨hd,hi,?_⟩
  intro S
  have hn : 0 ≤ (if i=j then (Real.exp (-physicalMatchingL p κ z j ξ))⁻¹ else 0) := by
    split_ifs <;> positivity
  have hh := hbnd S
  dsimp only at hh ⊢
  nlinarith [mul_nonneg (show 0 ≤ C*V by positivity) hn]

end PlanarArxiv.Construction
