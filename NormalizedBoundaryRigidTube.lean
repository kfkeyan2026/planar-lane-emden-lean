import NormalizedBoundaryLocalGraph
import NormalizedBoundaryGraphTube

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
namespace PlanarPDE.NormalizedBoundary
open RadialPower.ProjectionBoundaryGeometry
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem plane_coordinates_measurePreserving :
    MeasurePreserving coordinatesToPlane.symm volume volume := by
  exact (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

theorem plane_coordinates_dist_le (x y : V) :
    dist (coordinatesToPlane.symm x) (coordinatesToPlane.symm y) ≤ dist x y := by
  change max (dist (x 0) (y 0)) (dist (x 1) (y 1)) ≤ dist x y
  exact max_le (PiLp.dist_apply_le x y 0) (PiLp.dist_apply_le x y 1)

def rigidArcTube (e : V ≃ₗᵢ[ℝ] V) (a : V) (χ : ℝ → ℝ) (l u t : ℝ) : Set V :=
  {z | ∃s∈Icc l u, dist z (Rigid.chart e a (coordinatesToPlane (s,χ s))) < t}

/-- Orthogonal translation and genuine Euclidean coordinates transfer the
proved graph tube estimate to the actual plane. -/
theorem rigid_arc_tube_volume (e : V ≃ₗᵢ[ℝ] V) (a : V)
    {χ : ℝ → ℝ} {L : NNReal} (hχ : LipschitzWith L χ)
    {l u t : ℝ} (hlu : l ≤ u) (ht : 0 < t) (ht1 : t ≤ 1) :
    volume (rigidArcTube e a χ l u t) ≤
      ENNReal.ofReal ((2*((L:ℝ)+1)*(u-l+2))*t) := by
  let T := Rigid.chart e a
  let F : V → ℝ × ℝ := fun z => coordinatesToPlane.symm (T.symm z)
  have hT : MeasurePreserving T.symm volume volume :=
    MeasurePreserving.symm T.toMeasurableEquiv (Rigid.chart_measurePreserving e a)
  have hF : MeasurePreserving F volume volume := plane_coordinates_measurePreserving.comp hT
  have hsub : rigidArcTube e a χ l u t ⊆ F ⁻¹' graphTube χ l u t := by
    rintro z ⟨s,hs,hzs⟩
    refine ⟨s,hs,?_⟩
    have hd := plane_coordinates_dist_le (T.symm z) (coordinatesToPlane (s,χ s))
    rw [ContinuousLinearEquiv.symm_apply_apply] at hd
    apply hd.trans_lt
    have heq : dist (T.symm z) (coordinatesToPlane (s,χ s)) =
        dist z (T (coordinatesToPlane (s,χ s))) := by
      calc
        dist (T.symm z) (coordinatesToPlane (s,χ s)) =
            dist (T.symm z) (T.symm (T (coordinatesToPlane (s,χ s)))) := by
              rw [T.symm_apply_apply]
        _ = dist z (T (coordinatesToPlane (s,χ s))) := by
          change dist (e.symm (z-a)) (e.symm (T (coordinatesToPlane (s,χ s))-a)) = _
          rw [e.symm.isometry.dist_eq,dist_sub_right]
    exact heq ▸ hzs
  exact (measure_mono hsub).trans
    ((hF.measure_preimage_le _).trans (lipschitz_graph_tube_volume hχ hlu ht ht1))

end PlanarPDE.NormalizedBoundary
