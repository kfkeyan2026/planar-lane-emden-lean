import RefinedActualMassRatios
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import RefinedMassRatioCalculus
import PaperRefinedCanonicalMatchingError
import RefinedExactCoefficientRatios

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.Matching
open scoped NNReal
namespace PlanarArxiv.Construction
open C1Algebra Geometric ProjectionCell ProjectedLinear MatchingGreen
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Actual finite mass ratios inherit the second-order common-shape error.
Both the mass lower bound and its small shifted derivative are derived. -/
theorem uniform_matched_mass_ratio_from_common_shape
    {k₀ k₁ m l u E C : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hE : 0 ≤ E) (hC : 0 ≤ C) :
    ∃ P B : ℝ, 1 < P ∧ 0 < B ∧ ∀ p κ : ℝ, P ≤ p → κ∈Icc k₀ k₁ →
      ∀ hp : 1 < p, ∀ hq : 1 < κ*p,
      ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X],
      ∀ (a b : X → ℝ) (x : X) (T : ℝ),
      BoundAt (fun y => a y-T) x (C/p) →
      BoundAt (fun y => b y-T) x (C/p) → |a x|≤E → |b x|≤E →
      BoundAt (fun y => massA (matchedProfile p κ (a y) hp hq)/
        massA (matchedProfile p κ (b y) hp hq)-1) x (B/p^2) ∧
      BoundAt (fun y => massB (matchedProfile p κ (a y) hp hq)/
        massB (matchedProfile p κ (b y) hp hq)-1) x (B/p^2) := by
  obtain ⟨P₁,D,_hP₁,hD,hjets⟩ := ExpansionParameterInterval.uniform_shifted_coefficient_jets hJ hk₀ hk hE
  obtain ⟨P₂,M,_hP₂,hM,hmass⟩ := actual_matched_masses_uniform_error hJ hk₀ hk hE
  let B := 4*D*C*(1+D*C)+1
  refine ⟨max 2 (max P₁ (max P₂ M)),B,
    (show (1:ℝ)<2 by norm_num).trans_le (le_max_left _ _),by dsimp [B]; positivity,?_⟩
  intro p κ hpP hκ hp hq X _ _ a b x T ha hb haE hbE
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp₁ : P₁ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hp₂ : P₂ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))
  have hpM : M ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))
  let Q (j : Bool) : ((ℝ×ℝ)×(ℝ×ℝ)) →L[ℝ] ℝ :=
    (if j then ContinuousLinearMap.snd ℝ ℝ ℝ else ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ×ℝ) (ℝ×ℝ))
  have hQ : ∀ j, ‖Q j‖ ≤ 1 := by
    intro j
    apply (Q j).opNorm_le_bound (by norm_num)
    intro y
    cases j
    · change ‖y.1.1‖ ≤ 1*‖y‖
      simpa only [one_mul] using (norm_fst_le y.1).trans (norm_fst_le y)
    · change ‖y.1.2‖ ≤ 1*‖y‖
      simpa only [one_mul] using (norm_snd_le y.1).trans (norm_fst_le y)
  let f (j : Bool) (t : ℝ) := Q j (shiftedCoefficient p κ t)
  have hf (j : Bool) : ∀ t ∈ Icc (-E) E,
      DifferentiableAt ℝ (f j) t ∧ ‖fderiv ℝ (f j) t‖ ≤ D/p := by
    intro t ht
    obtain ⟨_,_,_,hs⟩ := hjets p κ t hp₁ hκ (abs_le.mpr ht)
    have hh := hs (Q j) (hQ j)
    refine ⟨hh.2.1.1,?_⟩
    have hd := hh.1.2.2
    simpa only [map_sub,fderiv_sub_const] using hd
  have hid (j : Bool) (t : ℝ) : f j t = if j then
      massB (matchedProfile p κ t hp hq) else massA (matchedProfile p κ t hp hq) := by
    cases j <;> simp only [f,Q,shiftedCoefficient_eq_actual p κ t hp hq]
    all_goals rfl
  have hsmall := hmass p κ (b x) hp₂ hκ hbE hp hq
  have hMp : M/p ≤ 1 := (div_le_one hp0).mpr hpM
  obtain ⟨hA,hB⟩ := canonical_masses_closed_form (hk₀.trans_le hκ.1)
  have hA2 : 2 < radialA κ := by rw [hA]; nlinarith [hk₀.trans_le hκ.1]
  have hB2 : 2 < radialB κ := by rw [hB]; nlinarith [one_div_pos.mpr (hk₀.trans_le hκ.1)]
  have hf1 (j : Bool) : 1 ≤ f j (b x) := by
    rw [hid]
    cases j
    · simp only [Bool.false_eq_true,if_false]
      have h := (neg_abs_le (massA (matchedProfile p κ (b x) hp hq)-radialA κ))
      linarith [abs_nonneg (massB (matchedProfile p κ (b x) hp hq)-radialB κ)]
    · simp only [if_true]
      have h := (neg_abs_le (massB (matchedProfile p κ (b x) hp hq)-radialB κ))
      linarith [abs_nonneg (massA (matchedProfile p κ (b x) hp hq)-radialA κ)]
  have hall (j : Bool) : BoundAt (fun y => f j (a y)/f j (b y)-1) x (B/p^2) := by
    have hh := scalar_mass_ratio_second_order hp.le hC hD.le ha hb haE hbE (hf j) (hf1 j)
    exact hh.mono (div_le_div_of_nonneg_right (by dsimp [B]; linarith) (sq_nonneg p))
  constructor
  · simpa only [hid,Bool.false_eq_true,if_false] using hall false
  · simpa only [hid,if_true] using hall true

/-- On every actual canonical matching branch, the literal two mass ratios
equal one to order p^-2 in the genuine center C1 first jet. -/
theorem uniform_actual_matched_mass_ratios {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations n Ω) :
    ∃ P B : ℝ, 1 < P ∧ 0 < B ∧ ∀ p κ : ℝ, P ≤ p → κ∈Icc k₀ k₁ →
      ∀ hp : 1 < p, ∀ hq : 1 < κ*p,
      ∀ z : (Fin n → Plane) → Fin n → ℝ×ℝ, ∀ ξ ∈ K,
      (∀ᶠ β in 𝓝 ξ, ‖z β-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
        (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β‖ ≤ 1 ∧
        matchingSystem p κ (canonicalRobin hΩ hb hgraph)
          (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β (z β) = 0) →
      ∀ i j, BoundAt (fun β => massA (matchedProfile p κ (z β j).2 hp hq)/
        massA (matchedProfile p κ (z β i).2 hp hq)-1) ξ (B/p^2) ∧
      BoundAt (fun β => massB (matchedProfile p κ (z β j).2 hp hq)/
        massB (matchedProfile p κ (z β i).2 hp hq)-1) ξ (B/p^2) := by
  obtain ⟨P₁,C,_hP₁,hC,herr⟩ := uniform_actual_matching_error_first_jet hΩ hb hgraph hk₀ hk hK hsub
  obtain ⟨P₂,E,M,V,_hP₂,hE,_hM,_hV,hjets⟩ :=
    uniform_actual_matching_jet_bounds hΩ hb hgraph hJ hk₀ hk hK hsub
  obtain ⟨P₃,B,hP₃,hB,hrat⟩ := uniform_matched_mass_ratio_from_common_shape hJ hk₀ hk hE.le hC.le
  refine ⟨max P₃ (max P₁ P₂),B,hP₃.trans_le (le_max_left _ _),hB,?_⟩
  intro p κ hpP hκ hp hq z ξ hξ hnear i j
  have hp₁ : P₁ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hp₂ : P₂ ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hpP)
  have hshape := (herr p κ hp₁ hκ z ξ hξ hnear).2.2.2.2
  have hnorm := (hjets p κ hp₂ hκ z ξ hξ hnear).1
  exact hrat p κ ((le_max_left _ _).trans hpP) hκ hp hq _
    (fun β => (z β j).2) (fun β => (z β i).2) ξ (radialT κ)
    (hshape j) (hshape i)
    ((norm_snd_le (z ξ j)).trans ((norm_le_pi_norm (z ξ) j).trans hnorm))
    ((norm_snd_le (z ξ i)).trans ((norm_le_pi_norm (z ξ) i).trans hnorm))

end PlanarArxiv.Construction
