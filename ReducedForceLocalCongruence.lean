import ReducedVectorPohozaev
import ReducedGradientNorm
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace RadialPower.ReducedEquations

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Neighborhood equality identifies the total geometric gradients,
without any differentiability assumption. -/
theorem smoothGradField_eq_of_eventuallyEq
    {u v : Plane → ℝ} {x : Plane}
    (h : u =ᶠ[nhds x] v) :
    DeGiorgi.smoothGradField u x = DeGiorgi.smoothGradField v x := by
  rw [smoothGradField_eq_gradient, smoothGradField_eq_gradient]
  unfold gradient
  rw [h.fderiv_eq]

/-- Fields identified on an open domain have equal original geometric
circle forces whenever every circle point lies in that domain. -/
theorem nonlinearForce_congr_on_open
    {Ω : Set Plane} (hΩ : IsOpen Ω)
    {p q : ℝ} {u v u' v' : Plane → ℝ} {ξ : Plane} {R : ℝ}
    (hu : EqOn u u' Ω) (hv : EqOn v v' Ω)
    (hcircle : ∀ θ : ℝ, ξ + R • circleNormal θ ∈ Ω) :
    nonlinearForce p q u v ξ R = nonlinearForce p q u' v' ξ R := by
  unfold nonlinearForce
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  have hx : ξ + R • circleNormal θ ∈ Ω := hcircle θ
  have hu_germ : u =ᶠ[nhds (ξ + R • circleNormal θ)] u' := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hu hy
  have hv_germ : v =ᶠ[nhds (ξ + R • circleNormal θ)] v' := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hv hy
  have hgu :
      DeGiorgi.smoothGradField u (ξ + R • circleNormal θ) =
        DeGiorgi.smoothGradField u' (ξ + R • circleNormal θ) :=
    smoothGradField_eq_of_eventuallyEq hu_germ
  have hgv :
      DeGiorgi.smoothGradField v (ξ + R • circleNormal θ) =
        DeGiorgi.smoothGradField v' (ξ + R • circleNormal θ) :=
    smoothGradField_eq_of_eventuallyEq hv_germ
  have he :
      nonlinearEnergy p q u v (ξ + R • circleNormal θ) =
        nonlinearEnergy p q u' v' (ξ + R • circleNormal θ) := by
    unfold nonlinearEnergy
    rw [hu hx, hv hx]
  dsimp only
  rw [hgu, hgv, he]

end RadialPower.ReducedEquations
