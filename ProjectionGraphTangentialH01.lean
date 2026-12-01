import ProjectionTangentialH01
import ProjectionGraphCoefficientField
import ProjectionWeakForcingReduction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace BigOperators
namespace RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- For a genuine finite-C2 compact graph, the actual scalar Poisson equation
forces its tangential weak derivative to lie in H01 on the half-plane. All
coefficient bounds and quotient estimates are proved upstream. -/
theorem compact_graph_poisson_tangential_memH01 {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {u : E → ℝ} (hu : DeGiorgi.MemH01 u UpperHalfPlane)
    (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane) {g : E → ℝ}
    (hg : MemLp g 2 (volume.restrict UpperHalfPlane))
    (heq : ∀ φ, DeGiorgi.MemH01 φ UpperHalfPlane →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ UpperHalfPlane,
      (∫ x in UpperHalfPlane, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
        ∫ x in UpperHalfPlane, g x*φ x) :
    DeGiorgi.MemH01 (fun x => w.weakGrad x 0) UpperHalfPlane := by
  obtain ⟨M,_,L,lam,hlam,hM,hL,hell⟩ := compact_C2_graph_coefficient_bounds hχ hc
  exact poisson_tangential_memH01 (isOpen_lt continuous_const (by fun_prop)) hL hM hlam
    (fun x _ v => hell x v) hu w hg heq 0 (fun _ _ => by simp)

theorem compact_graph_forcing_tangential_memH01 {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ)
    {u : E → ℝ} (hu : DeGiorgi.MemH01 u UpperHalfPlane)
    (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane) {F : E → E} {g : E → ℝ}
    (wF : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => F x j) UpperHalfPlane)
    (hg : MemLp g 2 (volume.restrict UpperHalfPlane))
    (heq : ∀ φ, DeGiorgi.MemH01 φ UpperHalfPlane →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ UpperHalfPlane,
      (∫ x in UpperHalfPlane, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
        (∫ x in UpperHalfPlane, ⟪F x,wφ.weakGrad x⟫_ℝ) + ∫ x in UpperHalfPlane, g x*φ x) :
    DeGiorgi.MemH01 (fun x => w.weakGrad x 0) UpperHalfPlane := by
  obtain ⟨hG,hEq⟩ := sobolev_forcing_scalar_reduction
    (isOpen_lt continuous_const (by fun_prop)) w wF hg heq
  exact compact_graph_poisson_tangential_memH01 hχ hc hu w hG hEq

end RadialPower.ProjectionBoundaryRegularity
