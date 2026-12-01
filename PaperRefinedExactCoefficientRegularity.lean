import RefinedExactCoefficientRegularity
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperRefinedActualCoefficientExpansion
import ReducedCanonicalOuterCoefficientBounds

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching Matching.C1Algebra MatchingGreen ProjectionCell ProjectedLinear Geometric
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Genuine C1 regularity of the literal finite-p coefficients, obtained
from the actual shifted coefficient map and the explicit amplitudes. -/
theorem exact_outer_coefficients_contDiffAt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p κ : ℝ} (hp : 1 < p) (hq : 1 < κ*p)
    {ell tau : X → ℝ} {x : X}
    (hell : ContDiffAt ℝ 1 ell x) (htau : ContDiffAt ℝ 1 tau x)
    (hs : ContDiffAt ℝ 1 (shiftedCoefficient p κ) (tau x)) :
    ContDiffAt ℝ 1 (fun y => exactOuterAlpha p κ (ell y) (tau y) hp hq) x ∧
    ContDiffAt ℝ 1 (fun y => exactOuterBeta p κ (ell y) (tau y) hp hq) x := by
  have hmA : ContDiffAt ℝ 1 (fun y => massA (matchedProfile p κ (tau y) hp hq)) x := by
    have hh := (hs.comp x htau).fst.fst
    convert hh using 1
    funext y
    dsimp only [Function.comp_apply]
    rw [shiftedCoefficient_eq_actual p κ (tau y) hp hq]
    rfl
  have hmB : ContDiffAt ℝ 1 (fun y => massB (matchedProfile p κ (tau y) hp hq)) x := by
    have hh := (hs.comp x htau).fst.snd
    convert hh using 1
    funext y
    dsimp only [Function.comp_apply]
    rw [shiftedCoefficient_eq_actual p κ (tau y) hp hq]
    rfl
  have ha : ContDiffAt ℝ 1 (fun y => amplitudeU p (κ*p) (p*concentrationRate κ+ell y)) x := by
    unfold amplitudeU
    fun_prop
  have hb : ContDiffAt ℝ 1 (fun y => amplitudeV p (κ*p) (p*concentrationRate κ+ell y)) x := by
    unfold amplitudeV
    fun_prop
  constructor
  · unfold exactOuterAlpha
    fun_prop
  · unfold exactOuterBeta
    fun_prop

/-- Uniform positivity and actual C1 regularity of the exact matched
coefficients on every original matching germ. No positivity or target
coefficient regularity is supplied as a hypothesis. -/
theorem uniform_actual_exact_coefficient_regular_bounds {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations n Ω) :
    ∃ P B b : ℝ, 1 < P ∧ 0 < B ∧ 0 < b ∧
      ∀ p κ : ℝ, P ≤ p → κ∈Icc k₀ k₁ → ∀ hp : 1<p, ∀ hq : 1<κ*p,
      ∀ z : (Fin n → Plane) → Fin n → ℝ×ℝ, ∀ ξ∈K,
      (∀ᶠ β in 𝓝 ξ, ‖z β-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
        (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β‖ ≤ 1 ∧
        matchingSystem p κ (canonicalRobin hΩ hb hgraph)
          (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β (z β) = 0) → ∀ i,
      let a := fun β => exactOuterAlpha p κ (z β i).1 (z β i).2 hp hq
      let b' := fun β => exactOuterBeta p κ (z β i).1 (z β i).2 hp hq
      ContDiffAt ℝ 1 a ξ ∧ ContDiffAt ℝ 1 b' ξ ∧
        b ≤ a ξ ∧ b ≤ b' ξ ∧ |a ξ|+|b' ξ|≤B := by
  obtain ⟨P₁,C,_hP₁,_hC,herr⟩ :=
    uniform_actual_matching_error_first_jet hΩ hb hgraph hk₀ hk hK hsub
  obtain ⟨P₂,E,M,V,_hP₂,hE,_hM,_hV,hjets⟩ :=
    uniform_actual_matching_jet_bounds hΩ hb hgraph hJ hk₀ hk hK hsub
  obtain ⟨P₃,D,_hP₃,_hD,hshift⟩ :=
    ExpansionParameterInterval.uniform_shifted_coefficient_jets hJ hk₀ hk hE.le
  obtain ⟨P₄,A,_hP₄,_hA,hval⟩ := actual_outer_coefficients_uniform_log_rate hJ hk₀ hk hE.le
  obtain ⟨B,b,hB,_hb,hcanon⟩ := canonical_outer_coefficients_uniform_bounds hk₀ hk
  have hlim : Tendsto (fun p:ℝ => A*(1+Real.log p)/p) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero] using logarithmic_error_scale_tendsto.const_mul A
  obtain ⟨P₅,hsmall⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by positivity : 0 < 2*Real.pi)))
  refine ⟨max 2 (max P₁ (max P₂ (max P₃ (max P₄ P₅)))),B+2*Real.pi,2*Real.pi,
    (show (1:ℝ)<2 by norm_num).trans_le (le_max_left _ _),by positivity,by positivity,?_⟩
  intro p κ hpP hκ hp hq z ξ hξ hnear i a b'
  have hp₁ : P₁≤p := (le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hp₂ : P₂≤p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))
  have hp₃ : P₃≤p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP)))
  have hp₄ : P₄≤p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))))
  have hp₅ : P₅≤p := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))))
  have hzc := (herr p κ hp₁ hκ z ξ hξ hnear).1
  have hzE := (hjets p κ hp₂ hκ z ξ hξ hnear).1
  have hell : |(z ξ i).1|≤E := (norm_fst_le _).trans ((norm_le_pi_norm _ i).trans hzE)
  have htau : |(z ξ i).2|≤E := (norm_snd_le _).trans ((norm_le_pi_norm _ i).trans hzE)
  have hzi : ContDiffAt ℝ 1 (fun β => z β i) ξ := (contDiffAt_pi.mp hzc) i
  have hc := exact_outer_coefficients_contDiffAt hp hq hzi.fst hzi.snd
    (hshift p κ (z ξ i).2 hp₃ hκ htau).2.2.1
  have he : |a ξ-canonicalOuterCoefficientU κ|+|b' ξ-canonicalOuterCoefficientV κ|≤2*Real.pi :=
    (hval p κ (z ξ i).1 (z ξ i).2 hp₄ hκ hell htau hp hq).trans (hsmall p hp₅).le
  have hκ0 := hk₀.trans_le hκ.1
  have hm : 2 ≤ radialB κ := by
    rw [(canonical_masses_closed_form hκ0).2]
    have hh : 0≤1/κ := by positivity
    linarith
  have hexpU : 1 ≤ Real.exp (1/(1+κ)) := Real.one_le_exp (by positivity)
  have hexpV : 1 ≤ Real.exp (κ/(1+κ)) := Real.one_le_exp (by positivity)
  have hcu : 4*Real.pi ≤ canonicalOuterCoefficientU κ := by
    unfold canonicalOuterCoefficientU
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hexpU
      (show 0≤2*Real.pi*radialB κ by positivity)]
  have hcv : 4*Real.pi ≤ canonicalOuterCoefficientV κ := by
    unfold canonicalOuterCoefficientV
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hexpV
      (show 0≤2*Real.pi*radialB κ by positivity)]
  refine ⟨hc.1,hc.2,?_,?_,?_⟩
  · linarith [neg_abs_le (a ξ-canonicalOuterCoefficientU κ),abs_nonneg (b' ξ-canonicalOuterCoefficientV κ)]
  · linarith [neg_abs_le (b' ξ-canonicalOuterCoefficientV κ),abs_nonneg (a ξ-canonicalOuterCoefficientU κ)]
  · have ha := abs_add_le (a ξ-canonicalOuterCoefficientU κ) (canonicalOuterCoefficientU κ)
    have hb' := abs_add_le (b' ξ-canonicalOuterCoefficientV κ) (canonicalOuterCoefficientV κ)
    simp only [sub_add_cancel] at ha hb'
    linarith [(hcanon κ hκ).1]

end PlanarArxiv.Construction
