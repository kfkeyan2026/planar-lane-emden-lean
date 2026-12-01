import AllPathSourceRobinActualGreenStress
import AllPathSourceRobinPuncturedGauss
import AllPathSourceRobinRadialCircle
import AllPathSourceRobinTranslatedPoleFlux
import AllPathSourceRobinShrinkingError

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace PlanarPDE.AllPathSourceRobin
open RadialPower.ReducedEquations RadialPower.ReversePohozaev RadialPower.ProjectedLinear
open RadialPower.SignedGreen RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The actual Green dilation stress on the original domain boundary has
the exact universal value, derived by punctured Gauss and a shrinking
physical circle around its genuine logarithmic pole. -/
theorem actual_green_boundary_radial (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (Γ : BoundaryGaussFunctional D) {a : Plane} (ha : a∈D.region) :
    Γ.flux (fun x=>covectorStress
      (canonicalSpatialDerivative D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,a))
      (canonicalSpatialDerivative D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,a)) (x-a)) =
      (2*Real.pi)⁻¹ := by
  let hb := D.compact.isBounded.subset subset_closure
  let G := fun x=>canonicalGreen D.isOpen hb hg (x,a)
  let L := fun x=>canonicalSpatialDerivative D.isOpen hb hg (x,a)
  let F := fun x=>covectorStress (L x) (L x) (x-a)
  let H := fun x=>-regularPartJoint D.isOpen hb hg (x,a)
  let t := (2*Real.pi)⁻¹
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp (D.isOpen.mem_nhds ha)
  let R := d/4
  have hR : 0<R := by dsimp [R]; positivity
  have hclosed : closedBall a (2*R) ⊆ D.region := by
    intro x hx
    apply hsub
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by dsimp [R]; linarith))
  have hH : ContDiffOn ℝ 1 H (ball a (2*R)) :=
    ((canonical_regular_harmonic D.isOpen hb hg ha).contDiffOn.of_le (by norm_num)).neg.mono
      (ball_subset_closedBall.trans hclosed)
  have hc : 2*Real.pi*t=1 := by dsimp [t]; field_simp
  have heG : G=logPolePotential a (2*Real.pi*t) H := by
    funext x
    dsimp only [G,H,logPolePotential,canonicalGreen]
    rw [hc]
    ring
  have ht : 2*Real.pi*t*t=t := by rw [hc,one_mul]
  obtain ⟨K,_hK,herror⟩ := PlanarPDE.AllPathSourceRobin.actual_log_pole_flux_error
    (a:=t) (b:=t) hR hH hH
  obtain ⟨hFc,hF1,hdiv⟩ := actual_green_radial_stress_regular D hg ha
  have hflux (r : ℝ) (hr : 0<r) (hrR : r≤R) :
      Γ.flux F = ∫θ in -Real.pi..Real.pi,r^2*(
        circleNormalDerivative G (physicalCircle a r θ) θ * circleNormalDerivative G (physicalCircle a r θ) θ-
        circleTangentDerivative G (physicalCircle a r θ) θ * circleTangentDerivative G (physicalCircle a r θ) θ) := by
    have hball : closedBall a (2*r)⊆D.region :=
      (closedBall_subset_closedBall (by linarith)).trans hclosed
    rw [punctured_field_boundary_flux_eq_circle D Γ hr hball hFc hF1 hdiv]
    apply intervalIntegral.integral_congr
    intro θ _
    have hx : physicalCircle a r θ∈D.region := by
      apply hball
      rw [physicalCircle_eq_circle,mem_closedBall,circlePoint_dist a hr.le]
      linarith
    dsimp only [F,L]
    rw [actual_green_closed_derivative_eq D hg a hx]
    simpa only [pow_two] using radial_circle_covector_flux_identity G a r θ
  change Γ.flux F=t
  apply constant_eq_of_shrinking_error (A:=2*Real.pi*(|t|+|t|)*K)
    (B:=4*Real.pi*K^2) hR
  intro r hr hrR
  have hh := herror r hr hrR
  rw [←heG,ht,←hflux r hr hrR] at hh
  convert! hh using 1; ring

end PlanarPDE.AllPathSourceRobin
