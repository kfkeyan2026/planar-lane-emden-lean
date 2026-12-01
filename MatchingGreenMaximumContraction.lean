import MatchingGreenLiftingOperator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The true maximum principle bounds a real harmonic function by its actual
boundary values, without introducing a regularity or norm estimate hypothesis. -/
theorem harmonic_norm_le_boundary {Ω : Set V} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {H : V → ℝ}
    (hH : ContinuousOn H (closure Ω)) (hh : HarmonicOnNhd H Ω)
    {M : ℝ} (hb : ∀ x ∈ frontier Ω, ‖H x‖ ≤ M) :
    ∀ x ∈ closure Ω, ‖H x‖ ≤ M := by
  have hz : ∀ x ∈ Ω, Laplacian.laplacian H x=0 := fun x hx => (hh x hx).2.eq_of_nhds
  have hu := DifferentialGeometry.Analysis.le_of_laplacian_nonneg_of_le_frontier
    hΩb.isCompact_closure hH.upperSemicontinuousOn
    (fun x hx => (hh x (hΩ.interior_eq ▸ hx)).1)
    (fun x hx => le_of_eq (hz x (hΩ.interior_eq ▸ hx)).symm)
    (C := M) (fun x hx => (le_abs_self (H x)).trans (hb x hx))
  have hl := DifferentialGeometry.Analysis.le_of_laplacian_nonneg_of_le_frontier
    hΩb.isCompact_closure hH.neg.upperSemicontinuousOn
    (fun x hx => (hh x (hΩ.interior_eq ▸ hx)).1.neg)
    (C := M) (by
      intro x hx
      rw [laplacian_neg,Pi.neg_apply,hz x (hΩ.interior_eq ▸ hx)]
      norm_num)
    (fun x hx => (neg_le_abs (H x)).trans (hb x hx))
  intro x hx
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨neg_le.mp (hl x hx),hu x hx⟩

/-- Boundary-sup contraction for the actual linear harmonic extension. -/
theorem liftingMap_boundary_norm {Ω : Set V} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) :
    let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩb.isCompact_closure
    ∀ (f : liftingData) (M : ℝ), 0 ≤ M →
      (∀ x ∈ frontier Ω, ‖(f : V → ℝ) x‖ ≤ M) →
      ‖liftingMap hΩ hΩb hgraph f‖ ≤ M := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩb.isCompact_closure
  dsimp only
  intro f M hM hb
  obtain ⟨hH,hh,hbdy⟩ := lifting_spec hΩ hΩb hgraph f
  apply (ContinuousMap.norm_le _ hM).mpr
  intro x
  change ‖lifting hΩ hΩb hgraph f x‖ ≤ M
  exact harmonic_norm_le_boundary hΩ hΩb hH.continuousOn hh
    (fun y hy => by rw [hbdy hy]; exact hb y hy) x x.property

end RadialPower.MatchingGreen
