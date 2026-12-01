import RefinedActualCoefficientFirstJet
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperRefinedExactCoefficientRegularity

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
open Matching MatchingGreen ProjectionCell Geometric
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual coefficients have small full configuration derivatives.
The genuine C1 coefficients are differentiated along unit lines only to
bound their already established Frechet derivatives. -/
theorem uniform_actual_exact_coefficient_derivative {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations n Ω) :
    ∃ P C : ℝ, 1 < P ∧ 0 < C ∧
      ∀ p κ : ℝ, P ≤ p → κ∈Icc k₀ k₁ → ∀ hp : 1<p, ∀ hq : 1<κ*p,
      ∀ z : (Fin n → Plane) → Fin n → ℝ×ℝ, ∀ ξ∈K,
      (∀ᶠ β in 𝓝 ξ, ‖z β-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
        (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β‖ ≤ 1 ∧
        matchingSystem p κ (canonicalRobin hΩ hb hgraph)
          (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β (z β) = 0) → ∀ i,
      ‖fderiv ℝ (fun β => exactOuterAlpha p κ (z β i).1 (z β i).2 hp hq) ξ‖ +
        ‖fderiv ℝ (fun β => exactOuterBeta p κ (z β i).1 (z β i).2 hp hq) ξ‖ ≤ C/p := by
  obtain ⟨P₁,A,b,hP₁,_hA,_hb,hreg⟩ :=
    uniform_actual_exact_coefficient_regular_bounds hΩ hb hgraph hJ hk₀ hk hK hsub
  obtain ⟨P₂,E,M,V,_hP₂,hE,hM,_hV,hjets⟩ :=
    uniform_actual_matching_jet_bounds hΩ hb hgraph hJ hk₀ hk hK hsub
  obtain ⟨P₃,C,_hP₃,hC,hcurve⟩ :=
    uniform_actual_outer_coefficient_C1 hJ hk₀ hk hE.le hM.le
  obtain ⟨P₄,D,_hP₄,_hD,herr⟩ :=
    uniform_actual_matching_error_first_jet hΩ hb hgraph hk₀ hk hK hsub
  refine ⟨max P₁ (max P₂ (max P₃ P₄)),2*C,
    hP₁.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ hpP hκ hp hq z ξ hξ hnear i
  have hp₁ : P₁≤p := (le_max_left _ _).trans hpP
  have hp₂ : P₂≤p := (le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hp₃ : P₃≤p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))
  have hp₄ : P₄≤p := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))
  let a := fun β => exactOuterAlpha p κ (z β i).1 (z β i).2 hp hq
  let b' := fun β => exactOuterBeta p κ (z β i).1 (z β i).2 hp hq
  obtain ⟨ha,hb',_⟩ := hreg p κ hp₁ hκ hp hq z ξ hξ hnear i
  have hz := (herr p κ hp₄ hκ z ξ hξ hnear).1.differentiableAt (by norm_num)
  obtain ⟨hzE,hzM,_⟩ := hjets p κ hp₂ hκ z ξ hξ hnear
  have hbound (v : Fin n → Plane) (hv : ‖v‖=1) :
      ‖fderiv ℝ a ξ v‖≤C/p ∧ ‖fderiv ℝ b' ξ v‖≤C/p := by
    have hline : HasDerivAt (fun t:ℝ => ξ+t • v) v 0 := by
      convert! ((hasDerivAt_id (0:ℝ)).smul_const v).const_add ξ using 1
      simp only [one_smul]
    have hzline : HasDerivAt (fun t:ℝ => z (ξ+t • v)) (fderiv ℝ z ξ v) 0 := by
      have hh : HasFDerivAt z (fderiv ℝ z ξ) (ξ+(0:ℝ) • v) := by
        simpa only [zero_smul,add_zero] using hz.hasFDerivAt
      exact hh.comp_hasDerivAt 0 hline
    have hzlineM : ‖deriv (fun t:ℝ => z (ξ+t • v)) 0‖≤M := by
      rw [hzline.deriv]
      exact ((fderiv ℝ z ξ).le_opNorm v).trans (by simpa only [hv,mul_one] using hzM)
    have hvalues : ∀ j,|(z (ξ+(0:ℝ) • v) j).1|≤E ∧ |(z (ξ+(0:ℝ) • v) j).2|≤E := by
      intro j
      simp only [zero_smul,add_zero]
      exact ⟨(norm_fst_le _).trans ((norm_le_pi_norm _ j).trans hzE),
        (norm_snd_le _).trans ((norm_le_pi_norm _ j).trans hzE)⟩
    obtain ⟨_,_,_,hsmall⟩ := hcurve p κ hp₃ hκ hp hq n
      (fun t:ℝ => z (ξ+t • v)) hzline.differentiableAt hvalues hzlineM i
    have hDa : HasDerivAt (fun t:ℝ => a (ξ+t • v)) (fderiv ℝ a ξ v) 0 := by
      have hh : HasFDerivAt a (fderiv ℝ a ξ) (ξ+(0:ℝ) • v) := by
        simpa only [zero_smul,add_zero] using (ha.differentiableAt (by norm_num)).hasFDerivAt
      exact hh.comp_hasDerivAt 0 hline
    have hDb : HasDerivAt (fun t:ℝ => b' (ξ+t • v)) (fderiv ℝ b' ξ v) 0 := by
      have hh : HasFDerivAt b' (fderiv ℝ b' ξ) (ξ+(0:ℝ) • v) := by
        simpa only [zero_smul,add_zero] using (hb'.differentiableAt (by norm_num)).hasFDerivAt
      exact hh.comp_hasDerivAt 0 hline
    change |deriv (fun t:ℝ => a (ξ+t • v)) 0|+
      |deriv (fun t:ℝ => b' (ξ+t • v)) 0|≤C/p at hsmall
    rw [hDa.deriv,hDb.deriv] at hsmall
    exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hsmall,
      (le_add_of_nonneg_left (abs_nonneg _)).trans hsmall⟩
  have haB : ‖fderiv ℝ a ξ‖≤C/p := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    exact (hbound v hv).1
  have hbB : ‖fderiv ℝ b' ξ‖≤C/p := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    exact (hbound v hv).2
  change ‖fderiv ℝ a ξ‖+‖fderiv ℝ b' ξ‖≤2*C/p
  exact (add_le_add haB hbB).trans_eq (by ring)

end PlanarArxiv.Construction
