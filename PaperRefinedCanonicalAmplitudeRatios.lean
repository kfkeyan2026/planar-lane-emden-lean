import RefinedCanonicalAmplitudeRatios
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperRefinedActualMassRatios
import RefinedAmplitudeRatioCalculus

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.Matching
open scoped NNReal
namespace PlanarArxiv.Construction
open C1Algebra ProjectionCell MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual amplitude ratios, on any canonical matching germ, have the
refined first-order expansion with genuine center derivatives and no log p. -/
theorem uniform_actual_amplitude_ratios_second_order {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations n Ω) :
    let R := canonicalRobin hΩ hb hgraph
    let G := fun x q => canonicalGreen hΩ hb hgraph (x,q)
    ∃ P C : ℝ, 1 < P ∧ 0 < C ∧ ∀ p κ : ℝ, P ≤ p → κ∈Icc k₀ k₁ →
      ∀ z : (Fin n → Plane) → Fin n → ℝ×ℝ, ∀ ξ ∈ K,
      (∀ᶠ β in 𝓝 ξ, ‖z β-leadingConfiguration κ R G β‖ ≤ 1 ∧
        matchingSystem p κ R G β (z β) = 0) → ∀ i j,
      let AU := fun β => amplitudeU p (κ*p) (p*concentrationRate κ+(z β j).1)/
        amplitudeU p (κ*p) (p*concentrationRate κ+(z β i).1)
      let AV := fun β => amplitudeV p (κ*p) (p*concentrationRate κ+(z β j).1)/
        amplitudeV p (κ*p) (p*concentrationRate κ+(z β i).1)
      BoundAt (fun β => AU β-1-4*Real.pi/(κ*p)*
        (configurationPhi R G β j-configurationPhi R G β i)) ξ (C/p^2) ∧
      BoundAt (fun β => AV β-1-4*Real.pi/p*
        (configurationPhi R G β j-configurationPhi R G β i)) ξ (C/p^2) ∧
      BoundAt AU ξ (Real.exp 1) ∧ BoundAt AV ξ (Real.exp 1) := by
  dsimp only
  obtain ⟨P₁,C₁,_hP₁,hC₁,herr⟩ := uniform_actual_matching_error_first_jet hΩ hb hgraph hk₀ hk hK hsub
  obtain ⟨P₂,E,M,V,_hP₂,hE,hM,_hV,hjets⟩ :=
    uniform_actual_matching_jet_bounds hΩ hb hgraph hJ hk₀ hk hK hsub
  obtain ⟨P₃,B₁,_hP₃,hB₁,hscale⟩ := scaling_exponents_uniform hk₀ hk
  obtain ⟨P₄,B₂,_hP₄,hB₂,hscale₂⟩ := scaling_exponents_uniform_second_order hk₀ hk
  let D := 2*(E+M)
  let A := D+2*C₁
  let B := B₁+B₂
  let C := 2*(B*D)^2+B*(2*C₁)+B*A+1
  have hD : 0 < D := by dsimp [D]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨max 2 (max P₁ (max P₂ (max P₃ (max P₄ (B*D))))),C,
    (show (1:ℝ)<2 by norm_num).trans_le (le_max_left _ _),hC,?_⟩
  intro p κ hpP hκ z ξ hξ hnear i j
  let AU := fun β => amplitudeU p (κ*p) (p*concentrationRate κ+(z β j).1)/
    amplitudeU p (κ*p) (p*concentrationRate κ+(z β i).1)
  let AV := fun β => amplitudeV p (κ*p) (p*concentrationRate κ+(z β j).1)/
    amplitudeV p (κ*p) (p*concentrationRate κ+(z β i).1)
  have hp2 : 2 ≤ p := (le_max_left _ _).trans hpP
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hp₁ : P₁ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hp₂ : P₂ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))
  have hp₃ : P₃ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP)))
  have hp₄ : P₄ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))))
  have hlarge : B*D ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))))
  obtain ⟨hzc,hediff,hev,heD,_hshape⟩ := herr p κ hp₁ hκ z ξ hξ hnear
  obtain ⟨hzE,hzM,_hzV⟩ := hjets p κ hp₂ hκ z ξ hξ hnear
  let d := fun β => (z β j).1-(z β i).1
  let h := fun β => 2*Real.pi*(configurationPhi (canonicalRobin hΩ hb hgraph)
    (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β j-
    configurationPhi (canonicalRobin hΩ hb hgraph)
    (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β i)
  have hcoord (k : Fin n) : BoundAt (fun β => (z β k).1) ξ (E+M) := by
    let Q : (Fin n → ℝ×ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj k)
    have hQ : ‖Q‖ ≤ 1 := by
      apply Q.opNorm_le_bound (by norm_num)
      intro y
      change ‖(y k).1‖ ≤ 1*‖y‖
      simpa only [one_mul] using (norm_fst_le (y k)).trans (norm_le_pi_norm y k)
    exact boundAt_clm_postcompose Q hQ (hzc.differentiableAt (by norm_num))
      (hzE.trans (le_add_of_nonneg_right hM.le)) (hzM.trans (le_add_of_nonneg_left hE.le))
  have hd : BoundAt d ξ D := by
    have hh := boundAt_sub (hcoord j) (hcoord i)
    convert hh using 1
    dsimp [D]; ring
  have he : BoundAt (fun β => d β-h β) ξ (2*C₁/p) := by
    have hh := (refined_matching_difference_bounds hp0 hediff hev heD).2.2 i j
    have hid : (fun β => physicalMatchingL p κ z j β-physicalMatchingL p κ z i β-
        2*Real.pi*(configurationPhi (canonicalRobin hΩ hb hgraph)
        (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β j-
        configurationPhi (canonicalRobin hΩ hb hgraph)
        (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β i)) = (fun β=>d β-h β) := by
      funext β; dsimp [physicalMatchingL,d,h]; ring
    rw [hid] at hh
    exact hh
  have hh : BoundAt h ξ A := by
    have hb := boundAt_sub hd he
    have hid : (fun β => d β-(d β-h β)) = h := by funext β; ring
    rw [hid] at hb
    apply hb.mono
    dsimp [A]
    linarith [div_le_self (show 0 ≤ 2*C₁ by positivity) hp1]
  obtain ⟨hcU,hcV,hcUB,hcVB⟩ := hscale p κ hp₃ hκ
  obtain ⟨_,_,hcU₂,hcV₂⟩ := hscale₂ p κ hp₄ hκ
  have hB₁' : B₁ ≤ B := le_add_of_nonneg_right hB₂.le
  have hB₂' : B₂ ≤ B := le_add_of_nonneg_left hB₁.le
  have hU : exponentU p (κ*p) ≤ B/p := hcUB.trans (div_le_div_of_nonneg_right hB₁' hp0.le)
  have hV : exponentV p (κ*p) ≤ B/p := hcVB.trans (div_le_div_of_nonneg_right hB₁' hp0.le)
  have hU₂ : |exponentU p (κ*p)-2/(κ*p)| ≤ B/p^2 :=
    hcU₂.trans (div_le_div_of_nonneg_right hB₂' (sq_nonneg p))
  have hV₂ : |exponentV p (κ*p)-2/p| ≤ B/p^2 :=
    hcV₂.trans (div_le_div_of_nonneg_right hB₂' (sq_nonneg p))
  have hbound (c c₀ : ℝ) (hc : 0 ≤ c) (hcb : c ≤ B/p) (hc₂ : |c-c₀|≤B/p^2) :
      BoundAt (fun β => Real.exp (c*d β)-1-c₀*h β) ξ (C/p^2) ∧
      BoundAt (fun β => Real.exp (c*d β)) ξ (Real.exp 1) := by
    have he := exp_refined_ratio_boundAt hp0 hA.le hB.le (by positivity : 0≤2*C₁) hD.le
      hc hcb hc₂ hlarge hd hh he
    have harg : BoundAt (fun β => c*d β) ξ 1 := by
      apply (boundAt_const_mul c hd).mono
      rw [abs_of_nonneg hc]
      exact ((mul_le_mul_of_nonneg_right hcb hD.le).trans_eq (by ring : (B/p)*D=B*D/p)).trans
        ((div_le_one hp0).mpr hlarge)
    exact ⟨he.mono (div_le_div_of_nonneg_right (by dsimp [C]; linarith) (sq_nonneg p)),
      exp_boundAt_of_small harg⟩
  have hu := hbound _ _ hcU.le hU hU₂
  have hv := hbound _ _ hcV.le hV hV₂
  have hAU : AU = fun β => Real.exp (exponentU p (κ*p)*d β) := by
    funext β; exact (actual_amplitude_ratios p (κ*p) (p*concentrationRate κ) _ _).1
  have hAV : AV = fun β => Real.exp (exponentV p (κ*p)*d β) := by
    funext β; exact (actual_amplitude_ratios p (κ*p) (p*concentrationRate κ) _ _).2
  refine ⟨?_,?_,?_,?_⟩
  · change BoundAt (fun β => AU β-1-4*Real.pi/(κ*p)*
        (configurationPhi (canonicalRobin hΩ hb hgraph)
        (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β j-
        configurationPhi (canonicalRobin hΩ hb hgraph)
        (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β i)) ξ (C/p^2)
    rw [hAU]
    convert hu.1 using 1
    funext β; dsimp [h]; ring
  · change BoundAt (fun β => AV β-1-4*Real.pi/p*
        (configurationPhi (canonicalRobin hΩ hb hgraph)
        (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β j-
        configurationPhi (canonicalRobin hΩ hb hgraph)
        (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β i)) ξ (C/p^2)
    rw [hAV]
    convert hv.1 using 1
    funext β; dsimp [h]; ring
  · change BoundAt AU ξ (Real.exp 1)
    rw [hAU]; exact hu.2
  · change BoundAt AV ξ (Real.exp 1)
    rw [hAV]; exact hv.2

end PlanarArxiv.Construction
