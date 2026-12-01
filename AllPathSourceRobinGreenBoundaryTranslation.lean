import AllPathSourceRobinActualGreenStress
import AllPathSourceRobinPuncturedGauss
import AllPathSourceRobinGreenTranslationCircle

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace PlanarPDE.AllPathSourceRobin
open RadialPower.ReducedEquations RadialPower.ProjectedLinear
open RadialPower.SignedGreen RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The actual original-domain boundary functional of each translation
stress equals the corresponding derivative of the canonical Robin function.
The pole is removed by a genuine cutoff and annular Gauss identity. -/
theorem actual_green_boundary_translation (D : Domain)
    (hg : ∀ x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (Γ : BoundaryGaussFunctional D) {a : V} (ha : a∈D.region) (i : Fin 2) :
    Γ.flux (fun x => covectorStress
      (canonicalSpatialDerivative D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,a))
      (canonicalSpatialDerivative D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,a))
      (EuclideanSpace.single i 1)) =
      DeGiorgi.smoothGradField (canonicalRobin D.isOpen
        (D.compact.isBounded.subset subset_closure) hg) a i := by
  let hb := D.compact.isBounded.subset subset_closure
  let G := fun x => canonicalGreen D.isOpen hb hg (x,a)
  let L := fun x => canonicalSpatialDerivative D.isOpen hb hg (x,a)
  let F := fun x => covectorStress (L x) (L x) (EuclideanSpace.single i 1)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (D.isOpen.mem_nhds ha)
  let R := r/8
  have hR : 0<R := by dsimp [R]; positivity
  have hclosed : closedBall a (2*R) ⊆ D.region := by
    intro x hx
    apply hsub
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by dsimp [R]; linarith))
  have hinside : ball a (4*R) ⊆ D.region := by
    intro x hx
    apply hsub
    exact mem_ball.mpr ((mem_ball.mp hx).trans (by dsimp [R]; linarith))
  obtain ⟨hFc,hF1,hdiv⟩ := actual_green_translation_stress_regular D hg ha i
  have hp := punctured_field_boundary_flux_eq_circle D Γ hR hclosed hFc hF1 hdiv
  have hx (θ : ℝ) : a+R • circleNormal θ∈D.region := by
    apply hinside
    rw [mem_ball,circlePoint_dist a hR.le θ]
    linarith
  have hne (θ : ℝ) : a+R • circleNormal θ≠a := by
    intro he
    have hd := circlePoint_dist a hR.le θ
    rw [he,dist_self] at hd
    linarith
  have hG (θ : ℝ) : ContDiffAt ℝ 1 G (a+R • circleNormal θ) :=
    (canonical_green_harmonicAt D.isOpen hb hg ha (hx θ) (hne θ)).1.of_le (by norm_num)
  have he : (∫ θ in -Real.pi..Real.pi,
      R*(F (physicalCircle a R θ) 0*Real.cos θ+
        F (physicalCircle a R θ) 1*Real.sin θ)) =
      circleStressFlux a R (DeGiorgi.smoothGradField G) (DeGiorgi.smoothGradField G) i := by
    rw [circleStressFlux_coordinate hG hG]
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only [F,L]
    rw [actual_green_closed_derivative_eq D hg a (by simpa only [physicalCircle_eq_circle] using hx θ)]
    rw [ordinary_covectorStress_row_component,ordinary_covectorStress_row_component]
  exact hp.trans (he.trans (congrArg (fun z : V => z i)
    (actual_green_translation_circle D.isOpen hb hg hR hinside)))

end PlanarPDE.AllPathSourceRobin
