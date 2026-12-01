import PaperConstructionGreenClosedJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower.MatchingGreen
open scoped NNReal
open Set Metric
open scoped ContDiff Topology
namespace PlanarArxiv.Construction
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine uniform closed-domain Green jet bounds and pole continuity on
compact interior pole families separated from the observation point. -/
theorem canonicalGreen_closed_compact_jets {Ω T : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    (hT : IsCompact T) (hTΩ : T ⊆ Ω) {r : ℝ} (hr : 0 < r) :
    (∃ B : ℝ, 0 < B ∧ ∀ ξ ∈ T, ∀ x ∈ closure Ω, r ≤ ‖x-ξ‖ →
      ContDiffWithinAt ℝ 1 (fun y => canonicalGreen hΩ hb hgraph (y,ξ)) (closure Ω) x ∧
      ∀ n : ℕ, n ≤ 1 →
        ‖iteratedFDerivWithin ℝ n (fun y => canonicalGreen hΩ hb hgraph (y,ξ)) (closure Ω) x‖ ≤ B) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ ξ ∈ T, ∀ η ∈ T, ‖ξ-η‖ < δ →
      ∀ x ∈ closure Ω, r ≤ ‖x-ξ‖ → r ≤ ‖x-η‖ →
        |canonicalGreen hΩ hb hgraph (x,ξ)-canonicalGreen hΩ hb hgraph (x,η)|+
        ‖fderivWithin ℝ (fun y => canonicalGreen hΩ hb hgraph (y,ξ)) (closure Ω) x-
          fderivWithin ℝ (fun y => canonicalGreen hΩ hb hgraph (y,η)) (closure Ω) x‖ < ε) := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  let S : Set (closure Ω × E) := (univ ×ˢ T) ∩ {z | r ≤ ‖(z.1 : E)-z.2‖}
  have hS : IsCompact S := (isCompact_univ.prod hT).inter_right
    (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub continuous_snd).norm))
  have hs : S ⊆ {z : closure Ω × E | z.2 ∈ Ω ∧ (z.1 : E) ≠ z.2} := by
    intro z hz
    refine ⟨hTΩ hz.1.2,?_⟩
    exact sub_ne_zero.mp (norm_pos_iff.mp (hr.trans_le hz.2))
  have hc := (closedGreenJetMap_continuousOn hΩ hb hgraph hholder hα₀ hα₀1).mono hs
  have hu := Metric.uniformContinuousOn_iff.mp (hS.uniformContinuousOn_of_continuous hc)
  constructor
  · obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn hc
    refine ⟨1+|B|,by positivity,?_⟩
    intro ξ hξ x hx hfar
    have hne : x ≠ ξ := sub_ne_zero.mp (norm_pos_iff.mp (hr.trans_le hfar))
    refine ⟨canonicalGreen_spatial_contDiffWithinAt hΩ hb hgraph hholder hα₀ hα₀1 (hTΩ hξ) hx hne,?_⟩
    have hh := (hB (⟨x,hx⟩,ξ) ⟨⟨mem_univ _,hξ⟩,hfar⟩).trans (le_abs_self B)
    change max |canonicalGreen hΩ hb hgraph (x,ξ)|
      ‖fderivWithin ℝ (fun y => canonicalGreen hΩ hb hgraph (y,ξ)) (closure Ω) x‖ ≤ |B| at hh
    intro n hn
    interval_cases n
    · rw [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs]
      exact (le_max_left _ _).trans (hh.trans (by linarith))
    · rw [norm_iteratedFDerivWithin_one _ (finite_C2_uniqueDiffOn_closure hΩ hgraph x hx)]
      exact (le_max_right _ _).trans (hh.trans (by linarith))
  · intro ε hε
    obtain ⟨δ,hδ,hdelta⟩ := hu (ε/2) (by positivity)
    refine ⟨δ,hδ,?_⟩
    intro ξ hξ η hη hdist x hx hfarξ hfarη
    have hh := hdelta (⟨x,hx⟩,ξ) ⟨⟨mem_univ _,hξ⟩,hfarξ⟩
      (⟨x,hx⟩,η) ⟨⟨mem_univ _,hη⟩,hfarη⟩ (by simpa [Prod.dist_eq,dist_eq_norm] using hdist)
    rw [dist_eq_norm] at hh
    change max |canonicalGreen hΩ hb hgraph (x,ξ)-canonicalGreen hΩ hb hgraph (x,η)|
      ‖fderivWithin ℝ (fun y => canonicalGreen hΩ hb hgraph (y,ξ)) (closure Ω) x-
        fderivWithin ℝ (fun y => canonicalGreen hΩ hb hgraph (y,η)) (closure Ω) x‖ < ε/2 at hh
    have h1 := (le_max_left _ _).trans_lt hh
    have h2 := (le_max_right _ _).trans_lt hh
    linarith

end PlanarArxiv.Construction
