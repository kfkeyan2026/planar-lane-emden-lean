import RefinedWeightedGreenStress

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Metric
open scoped Topology ContDiff
namespace PlanarPDE.AllPathSourceRobin
open RadialPower.ReducedEquations RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The literal one-pole Green translation stress equals the actual Robin
gradient on every sufficiently small circle, not merely asymptotically. -/
theorem actual_green_translation_circle {Ω : Set V} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω)
    (hg : ∀ x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {a : V} {R : ℝ} (hR : 0<R) (hinside : ball a (4*R) ⊆ Ω) :
    circleStressFlux a R
      (DeGiorgi.smoothGradField (fun x => canonicalGreen hΩ hb hg (x,a)))
      (DeGiorgi.smoothGradField (fun x => canonicalGreen hΩ hb hg (x,a))) =
      DeGiorgi.smoothGradField (canonicalRobin hΩ hb hg) a := by
  let ξ : Fin 1 → V := fun _ => a
  let c : Fin 1 → ℝ := fun _ => 1
  have hs : ∀ i j : Fin 1,i≠j → Disjoint (ball (ξ i) (4*R)) (ball (ξ j) (4*R)) := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  have hh := canonical_weighted_green_stress_at_radius hΩ hb hg hR hR
    (show R<4*R by linarith) ξ (fun _ => hinside) hs c c 0
  have he : canonicalWeightedGreenSum hΩ hb hg ξ c =
      (fun x => canonicalGreen hΩ hb hg (x,a)) := by
    funext x
    simp [canonicalWeightedGreenSum,ξ,c]
  rw [he] at hh
  simpa [ξ,c] using hh

end PlanarPDE.AllPathSourceRobin
