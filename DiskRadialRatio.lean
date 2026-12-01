import RadialComparison
import RadialProfile
import RadialLaplacian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter
open scoped Topology

namespace PlanarRadial

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A function is radial on the disk precisely when it agrees at points
of the same norm. This assumes no one-dimensional differential equation. -/
def RadialOnDisk (w : Plane → ℝ) : Prop :=
  ∀ x y, x ∈ Metric.ball (0 : Plane) 1 → y ∈ Metric.ball (0 : Plane) 1 →
    ‖x‖ = ‖y‖ → w x = w y

lemma radial_eq_rayProfile {w : Plane → ℝ} (hrad : RadialOnDisk w)
    {e : Plane} (he : ‖e‖ = 1) {x : Plane} (hx : x ∈ Metric.ball (0 : Plane) 1) :
    w x = rayProfile w e ‖x‖ := by
  apply hrad x (‖x‖ • e) hx
  · simpa [Metric.mem_ball, dist_zero_right, norm_ray he (norm_nonneg x)] using hx
  · exact (norm_ray he (norm_nonneg x)).symm

/-- The classical planar equation gives the radial ODE. The profile is
restriction to a straight line; its center regularity follows from the PDE
solution's C² regularity on the open disk. -/
theorem radial_ode_of_planar_pde
    {w : Plane → ℝ} {f : ℝ → ℝ} {e : Plane} (he : ‖e‖ = 1)
    (hC2 : ∀ x ∈ Metric.ball (0 : Plane) 1, ContDiffAt ℝ 2 w x)
    (hrad : RadialOnDisk w)
    (hPDE : ∀ x ∈ Metric.ball (0 : Plane) 1,
      -Laplacian.laplacian w x = f ‖x‖)
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    deriv (deriv (rayProfile w e)) r + deriv (rayProfile w e) r / r = -f r := by
  have hnorm : ‖r • e‖ = r := norm_ray he hr.1.le
  have hx : r • e ∈ Metric.ball (0 : Plane) 1 := by
    simpa [Metric.mem_ball, dist_zero_right, hnorm] using hr.2
  have hne : r • e ≠ 0 := by
    intro hz
    have : r = 0 := by simpa [hz] using hnorm.symm
    linarith [hr.1]
  have heq : w =ᶠ[𝓝 (r • e)] (fun y => rayProfile w e ‖y‖) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact radial_eq_rayProfile hrad he hy
  have hΔ := (InnerProductSpace.laplacian_congr_nhds heq).eq_of_nhds
  have hprof : ContDiffAt ℝ 2 (rayProfile w e) ‖r • e‖ := by
    rw [hnorm]
    exact rayProfile_contDiffAt he hC2 ⟨hr.1.le, hr.2⟩
  have hpde := hPDE (r • e) hx
  rw [hΔ, RadialLaplacian.laplacian_radial hne hprof, hnorm] at hpde
  linarith

/-- Lemma 6.4, monotonicity assertion, derived from the actual planar
Laplacian. Nonnegativity of the source is unnecessary for this assertion. -/
theorem disk_radial_ratio_antitone
    {w : Plane → ℝ} {f : ℝ → ℝ} {e : Plane} (he : ‖e‖ = 1)
    (hc : ContinuousOn w (Metric.closedBall (0 : Plane) 1))
    (hC2 : ∀ x ∈ Metric.ball (0 : Plane) 1, ContDiffAt ℝ 2 w x)
    (hrad : RadialOnDisk w)
    (hb : ∀ x ∈ Metric.sphere (0 : Plane) 1, w x = 0)
    (hf : AntitoneOn f (Ioo 0 1))
    (hPDE : ∀ x ∈ Metric.ball (0 : Plane) 1,
      -Laplacian.laplacian w x = f ‖x‖) :
    AntitoneOn (fun r => rayProfile w e r / (1 - r ^ 2)) (Ioo 0 1) := by
  exact radial_ratio_antitone_of_c2_ode (rayProfile w e) f
    (rayProfile_continuousOn he hc) (fun _ hr => rayProfile_contDiffAt he hC2 hr)
    hf (fun _ hr => radial_ode_of_planar_pde he hC2 hrad hPDE hr)
    (rayProfile_boundary he hb)

/-- Lemma 6.4, including its strict comparison conclusion. The statement
uses only classical planar solution data and radiality, not the conclusion
or its one-dimensional ODE as a hypothesis. -/
theorem disk_radial_ratio
    {w : Plane → ℝ} {f : ℝ → ℝ} {e : Plane} (he : ‖e‖ = 1)
    (hc : ContinuousOn w (Metric.closedBall (0 : Plane) 1))
    (hC2 : ∀ x ∈ Metric.ball (0 : Plane) 1, ContDiffAt ℝ 2 w x)
    (hrad : RadialOnDisk w)
    (hb : ∀ x ∈ Metric.sphere (0 : Plane) 1, w x = 0)
    (hp : ∀ x ∈ Metric.ball (0 : Plane) 1, 0 < w x)
    (hf : AntitoneOn f (Ioo 0 1))
    (hPDE : ∀ x ∈ Metric.ball (0 : Plane) 1,
      -Laplacian.laplacian w x = f ‖x‖)
    {r₀ r₁ : ℝ} (h₀ : 0 < r₀) (h₁ : r₀ < r₁) (h₂ : r₁ < 1) :
    rayProfile w e r₁ / rayProfile w e r₀ ≤ (1 - r₁ ^ 2) / (1 - r₀ ^ 2) ∧
      (1 - r₁ ^ 2) / (1 - r₀ ^ 2) < 1 := by
  exact radial_ratio_consequence (rayProfile w e)
    (fun _ hr => rayProfile_positive he hp hr)
    (disk_radial_ratio_antitone he hc hC2 hrad hb hf hPDE) h₀ h₁ h₂

/-- Coordinate-free consequence: compare the solution at any two points of
strictly ordered positive radii, without specifying a unit ray. -/
theorem disk_radial_ratio_points
    {w : Plane → ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn w (Metric.closedBall (0 : Plane) 1))
    (hC2 : ∀ x ∈ Metric.ball (0 : Plane) 1, ContDiffAt ℝ 2 w x)
    (hrad : RadialOnDisk w)
    (hb : ∀ x ∈ Metric.sphere (0 : Plane) 1, w x = 0)
    (hp : ∀ x ∈ Metric.ball (0 : Plane) 1, 0 < w x)
    (hf : AntitoneOn f (Ioo 0 1))
    (hPDE : ∀ x ∈ Metric.ball (0 : Plane) 1,
      -Laplacian.laplacian w x = f ‖x‖)
    {x₀ x₁ : Plane} (h₀ : 0 < ‖x₀‖) (h₁ : ‖x₀‖ < ‖x₁‖) (h₂ : ‖x₁‖ < 1) :
    w x₁ / w x₀ ≤ (1 - ‖x₁‖ ^ 2) / (1 - ‖x₀‖ ^ 2) ∧
      (1 - ‖x₁‖ ^ 2) / (1 - ‖x₀‖ ^ 2) < 1 := by
  let e : Plane := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he : ‖e‖ = 1 := by simp [e]
  have hx₀ : x₀ ∈ Metric.ball (0 : Plane) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using h₁.trans h₂
  have hx₁ : x₁ ∈ Metric.ball (0 : Plane) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using h₂
  rw [radial_eq_rayProfile hrad he hx₀, radial_eq_rayProfile hrad he hx₁]
  exact disk_radial_ratio he hc hC2 hrad hb hp hf hPDE h₀ h₁ h₂

end PlanarRadial

#print axioms PlanarRadial.radial_ode_of_planar_pde
#print axioms PlanarRadial.disk_radial_ratio_antitone
#print axioms PlanarRadial.disk_radial_ratio


#print axioms PlanarRadial.disk_radial_ratio_points

