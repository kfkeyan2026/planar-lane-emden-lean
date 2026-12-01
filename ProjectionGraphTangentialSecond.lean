import ProjectionTangentialSecondDerivative
import ProjectionGraphCoefficientField

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- For a genuine finite-C2 compact graph, all coefficient constants are
proved from the graph itself. One constant is chosen before every solution,
forcing and tangential second weak derivative. -/
theorem compact_graph_poisson_tangential_second {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    ∃ C > 0, ∀ {u : E → ℝ}, DeGiorgi.MemH01 u UpperHalfPlane →
      ∀ (w : DeGiorgi.MemW1pWitness 2 u UpperHalfPlane) {g : E → ℝ},
      MemLp g 2 (volume.restrict UpperHalfPlane) →
      (∀ φ, DeGiorgi.MemH01 φ UpperHalfPlane →
        ∀ wφ : DeGiorgi.MemW1pWitness 2 φ UpperHalfPlane,
        (∫ x in UpperHalfPlane, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
          ∫ x in UpperHalfPlane, g x*φ x) →
      ∀ j : Fin 2, ∃ G : E → ℝ, MemLp G 2 (volume.restrict UpperHalfPlane) ∧
        DeGiorgi.HasWeakPartialDeriv 0 G (fun x => w.weakGrad x j) UpperHalfPlane ∧
        eLpNorm G 2 (volume.restrict UpperHalfPlane) ≤
          ENNReal.ofReal (C*(l2Size UpperHalfPlane w.weakGrad+l2Size UpperHalfPlane g)) := by
  obtain ⟨M,_,L,lam,hlam,hM,hL,hell⟩ := compact_C2_graph_coefficient_bounds hχ hc
  refine ⟨((L : ℝ)+1)/lam, div_pos (by positivity) hlam, ?_⟩
  intro u hu w g hg heq j
  obtain ⟨G,hG,hD,hGn⟩ := poisson_tangential_second_weak_derivative
    (isOpen_lt continuous_const (by fun_prop)) hL hM hlam
    (fun x _ v => hell x v) hu w hg heq 0 (fun _ _ => by simp) j
  refine ⟨G,hG,hD,hGn.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff_of_pos_right hlam).mpr
  have hu0 := l2Size_nonneg UpperHalfPlane w.weakGrad
  have hg0 := l2Size_nonneg UpperHalfPlane g
  nlinarith [L.coe_nonneg]

end RadialPower.ProjectionBoundaryRegularity
