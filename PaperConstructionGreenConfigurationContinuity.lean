import PaperConstructionGreenCompactBounds
import ConstructionFiniteCoefficientJets
import ConstructionCanonicalCoefficientBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Metric
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual canonical Green expansions vary uniformly in C1 on the closed
domain away from both configurations, uniformly in the exponent ratio. -/
theorem canonical_green_configuration_closed_continuity {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {K : Set (Fin N → E)} (hK : IsCompact K) (hinside : ∀ ξ ∈ K, ∀ i, ξ i ∈ Ω)
    {k₀ k₁ r : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hr : 0 < r) :
    ∀ ε > 0, ∃ δ > 0, ∀ ξ ∈ K, ∀ ζ ∈ K, ‖ξ-ζ‖ < δ → ∀ κ ∈ Icc k₀ k₁,
      let eU := fun y : E => ∑ i, canonicalOuterCoefficientU κ*
        (canonicalGreen hΩ hb hgraph (y,ξ i)-canonicalGreen hΩ hb hgraph (y,ζ i))
      let eV := fun y : E => ∑ i, canonicalOuterCoefficientV κ*
        (canonicalGreen hΩ hb hgraph (y,ξ i)-canonicalGreen hΩ hb hgraph (y,ζ i))
      ∀ x ∈ closure Ω, (∀ i, r ≤ ‖x-ξ i‖) → (∀ i, r ≤ ‖x-ζ i‖) →
        ContDiffWithinAt ℝ 1 eU (closure Ω) x ∧ ContDiffWithinAt ℝ 1 eV (closure Ω) x ∧
        ∀ n : ℕ, n ≤ 1 → ‖iteratedFDerivWithin ℝ n eU (closure Ω) x‖+
          ‖iteratedFDerivWithin ℝ n eV (closure Ω) x‖ < ε := by
  let T : Set E := ⋃ i : Fin N, (fun ξ : Fin N → E => ξ i) '' K
  have hT : IsCompact T := isCompact_iUnion fun i => hK.image (continuous_apply i)
  have hTΩ : T ⊆ Ω := by
    intro x hx
    obtain ⟨i,ξ,hξ,rfl⟩ := mem_iUnion.mp hx
    exact hinside ξ hξ i
  obtain ⟨B,hB,hcoeff⟩ := canonical_outer_coefficients_uniform_bound hk₀ hk
  have hG := canonicalGreen_closed_compact_jets hΩ hb hgraph hholder hα₀ hα₀1 hT hTΩ hr
  intro ε hε
  let b := ε/(2*((N : ℝ)+1)*B)
  have hbpos : 0 < b := by dsimp [b]; positivity
  obtain ⟨δ,hδ,hdelta⟩ := hG.2 b hbpos
  refine ⟨δ,hδ,?_⟩
  intro ξ hξ ζ hζ hdist κ hκ eU eV x hx hfarξ hfarζ
  let F := fun i (y : E) => canonicalGreen hΩ hb hgraph (y,ξ i)-canonicalGreen hΩ hb hgraph (y,ζ i)
  have huniq := finite_C2_uniqueDiffOn_closure hΩ hgraph
  have hcur i : ContDiffWithinAt ℝ 1 (fun y => canonicalGreen hΩ hb hgraph (y,ξ i)) (closure Ω) x :=
    canonicalGreen_spatial_contDiffWithinAt hΩ hb hgraph hholder hα₀ hα₀1 (hinside ξ hξ i) hx
      (sub_ne_zero.mp (norm_pos_iff.mp (hr.trans_le (hfarξ i))))
  have hlim i : ContDiffWithinAt ℝ 1 (fun y => canonicalGreen hΩ hb hgraph (y,ζ i)) (closure Ω) x :=
    canonicalGreen_spatial_contDiffWithinAt hΩ hb hgraph hholder hα₀ hα₀1 (hinside ζ hζ i) hx
      (sub_ne_zero.mp (norm_pos_iff.mp (hr.trans_le (hfarζ i))))
  have hF i : ContDiffWithinAt ℝ 1 (F i) (closure Ω) x := (hcur i).sub (hlim i)
  have hFb i n (hn : n ≤ 1) : ‖iteratedFDerivWithin ℝ n (F i) (closure Ω) x‖ ≤ b := by
    have hi : ‖ξ i-ζ i‖ < δ := (norm_le_pi_norm (ξ-ζ) i).trans_lt hdist
    have hj := hdelta (ξ i) (mem_iUnion.mpr ⟨i,ξ,hξ,rfl⟩)
      (ζ i) (mem_iUnion.mpr ⟨i,ζ,hζ,rfl⟩) hi x hx (hfarξ i) (hfarζ i)
    interval_cases n
    · rw [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs]
      exact ((le_add_of_nonneg_right (norm_nonneg _)).trans_lt hj).le
    · rw [norm_iteratedFDerivWithin_one _ (huniq x hx)]
      change ‖fderivWithin ℝ (fun y => canonicalGreen hΩ hb hgraph (y,ξ i)-
        canonicalGreen hΩ hb hgraph (y,ζ i)) (closure Ω) x‖ ≤ b
      rw [fderivWithin_fun_sub (huniq x hx)
        ((hcur i).differentiableWithinAt (by norm_num))
        ((hlim i).differentiableWithinAt (by norm_num))]
      exact ((le_add_of_nonneg_left (abs_nonneg _)).trans_lt hj).le
  have hU := finite_coefficient_within_jet_bound huniq hx (fun _ => canonicalOuterCoefficientU κ) F hF hFb
  have hV := finite_coefficient_within_jet_bound huniq hx (fun _ => canonicalOuterCoefficientV κ) F hF hFb
  refine ⟨hU.1,hV.1,?_⟩
  intro n hn
  have hUn := hU.2 n hn
  have hVn := hV.2 n hn
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hUn hVn
  calc
    _ ≤ ((N : ℝ)*|canonicalOuterCoefficientU κ|)*b+((N : ℝ)*|canonicalOuterCoefficientV κ|)*b :=
      add_le_add hUn hVn
    _ = (N : ℝ)*(|canonicalOuterCoefficientU κ|+|canonicalOuterCoefficientV κ|)*b := by ring
    _ ≤ ((N : ℝ)+1)*B*b := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (hcoeff κ hκ) (Nat.cast_nonneg N)).trans
        (mul_le_mul_of_nonneg_right (by linarith) hB.le)) hbpos.le
    _ = ε/2 := by dsimp [b]; field_simp
    _ < ε := by linarith

end PlanarArxiv.Construction
