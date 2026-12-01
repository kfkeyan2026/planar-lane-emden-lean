import CorrectionOriginalRadiusSupply
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperCorrectionBackgroundRadiusIdentity
import PaperCorrectionBackgroundIdentityTransfer
import PaperActualBackgroundFamily

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Supply actual backgrounds with the original geometric radius and
identify them with any already selected canonical family using another
radius. Every actual correction is carried over with exactly the same
functions and multipliers; no background field is relabelled. -/
theorem original_radius_backgrounds_for_selected_family {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hρ : 0 < ρ) {K : Set (Fin N → E)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations N Ω)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃ H Cg P : ℝ, 0 ≤ H ∧ 0 < Cg ∧ 0 < P ∧ ∀ p ≥ P,
    ∀ (ρ' H' Cg' Cr' : ℝ) (K' : Set (Fin N → E)),
    ∀ d' : (Icc k₀ k₁ × K) → ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ' H' Cg' Cr' m K',
    (∀ t, (d' t).p = p) → (∀ t, (d' t).κ = t.1) → (∀ t, (d' t).ξ = t.2) →
    (∀ t, ‖(d' t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
      (fun x y => canonicalGreen hΩ hb hgraph (x,y)) t.2‖ ≤ 1) →
    ∃ d : (Icc k₀ k₁ × K) → ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cg m K,
      (∀ t, (d t).p = p) ∧ (∀ t, (d t).κ = t.1) ∧ (∀ t, (d t).ξ = t.2) ∧
      (∀ t, ‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
        (fun x y => canonicalGreen hΩ hb hgraph (x,y)) t.2‖ < 1) ∧
      (∀ t, (d t).z=(d' t).z ∧ EqOn (d t).sumU (d' t).sumU (closure Ω) ∧
        EqOn (d t).sumV (d' t).sumV (closure Ω) ∧
        (d t).closedU=(d' t).closedU ∧ (d t).closedV=(d' t).closedV) ∧
      ∀ (χ : ℝ → ℝ) (η C : ℝ) (t : Icc k₀ k₁ × K),
      ∀ w' : ActualNonlinearCorrection (d' t) χ η C,
      ∃ w : ActualNonlinearCorrection (d t) χ η C,
        w.φ=w'.φ ∧ w.ψ=w'.ψ ∧ w.c=w'.c := by
  obtain ⟨H,Cg,P₀,hH,hCg,hP₀,hfamily⟩ := actual_matching_background_family
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hK hsub hρ hinside hsep
  obtain ⟨P₁,hP₁,hident⟩ := canonical_background_radius_identity hΩ hb hgraph hk₀ hk hK hsub
  refine ⟨H,Cg,P₀+P₁,hH,hCg,by positivity,?_⟩
  intro p hp ρ' H' Cg' Cr' K' d' hdp' hdk' hdx' htube'
  obtain ⟨d,hdp,hdk,hdx,htube⟩ := hfamily p (by linarith)
  have he (t : Icc k₀ k₁ × K) :
      (d t).z=(d' t).z ∧ EqOn (d t).sumU (d' t).sumU (closure Ω) ∧
      EqOn (d t).sumV (d' t).sumV (closure Ω) ∧
      (d t).closedU=(d' t).closedU ∧ (d t).closedV=(d' t).closedV := by
    apply hident ρ H Cg Cg m ρ' H' Cg' Cr' m K K' (d t) (d' t)
    · rw [hdp]; linarith
    · rw [hdx]; exact t.2.property
    · rw [hdp,hdp']
    · rw [hdk,hdk']
    · rw [hdx,hdx']
    · simpa only [hdk,hdx] using (htube t).le
    · simpa only [hdk',hdx'] using htube' t
  refine ⟨d,hdp,hdk,hdx,htube,he,?_⟩
  intro χ η C t w'
  exact actual_correction_transfer_background
    (by rw [hdp',hdp]) (by rw [hdk',hdk]) (by rw [hdx',hdx])
    (he t).1.symm (he t).2.1.symm (he t).2.2.1.symm χ η C w'

end PlanarArxiv.Construction
