import DiskDirichletLocalUniqueness
import DiskSolutionComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace DiskRadialFamily

/-- Only disk data are required: regularity in the open radial interval,
continuity at the boundary, positive interior values and the actual equations. -/
structure DiskProfile (p q : ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  continuous_u : ContinuousOn u (Icc 0 1)
  continuous_v : ContinuousOn v (Icc 0 1)
  smooth_u : ∀ r ∈ Ico 0 1, ContDiffAt ℝ 2 u r
  smooth_v : ∀ r ∈ Ico 0 1, ContDiffAt ℝ 2 v r
  positive_u : ∀ r ∈ Ico 0 1, 0 < u r
  positive_v : ∀ r ∈ Ico 0 1, 0 < v r
  boundary_u : u 1=0
  boundary_v : v 1=0
  equation_u : ∀ r ∈ Ioo 0 1, deriv (deriv u) r+deriv u r/r= -positivePower p (v r)
  equation_v : ∀ r ∈ Ioo 0 1, deriv (deriv v) r+deriv v r/r= -positivePower q (u r)

def profileOfPlanar {p q : ℝ} (sol : PlanarPDE.Solution PlanarPDE.unitDisk p q)
    (hru : RadialOnDisk sol.u) (hrv : RadialOnDisk sol.v)
    {e : PlanarRadial.Plane} (he : ‖e‖=1) : DiskProfile p q where
  u := rayProfile sol.u e
  v := rayProfile sol.v e
  continuous_u := rayProfile_continuousOn he (by simpa only [PlanarPDE.unitDisk_closure] using sol.continuous_u)
  continuous_v := rayProfile_continuousOn he (by simpa only [PlanarPDE.unitDisk_closure] using sol.continuous_v)
  smooth_u := fun r hr => rayProfile_contDiffAt he sol.smooth_u hr
  smooth_v := fun r hr => rayProfile_contDiffAt he sol.smooth_v hr
  positive_u := by
    intro r hr
    apply sol.positive_u
    simpa only [PlanarPDE.unitDisk,Metric.mem_ball,dist_zero_right,norm_ray he hr.1] using hr.2
  positive_v := by
    intro r hr
    apply sol.positive_v
    simpa only [PlanarPDE.unitDisk,Metric.mem_ball,dist_zero_right,norm_ray he hr.1] using hr.2
  boundary_u := rayProfile_boundary he (by simpa only [PlanarPDE.unitDisk_frontier] using sol.boundary_u)
  boundary_v := rayProfile_boundary he (by simpa only [PlanarPDE.unitDisk_frontier] using sol.boundary_v)
  equation_u := by
    intro r hr
    have hh := radial_ode_of_planar_pde he sol.smooth_u hru
      (f:=fun t => (rayProfile sol.v e t)^p) (by
        intro x hx
        rw [sol.equation_u x hx,radial_eq_rayProfile hrv he hx]) hr
    simpa only [positivePower,max_eq_left (rayProfile_positive he sol.positive_v hr).le] using hh
  equation_v := by
    intro r hr
    have hh := radial_ode_of_planar_pde he sol.smooth_v hrv
      (f:=fun t => (rayProfile sol.u e t)^q) (by
        intro x hx
        rw [sol.equation_v x hx,radial_eq_rayProfile hru he hx]) hr
    simpa only [positivePower,max_eq_left (rayProfile_positive he sol.positive_u hr).le] using hh

theorem DiskProfile.local_equations {p q : ℝ} (sol : DiskProfile p q)
    (hp : 0 < p) (hq : 0 < q) {R : ℝ} (hR : R < 1) :
    LocalEquation R sol.u (deriv sol.u) (fun r => -positivePower p (sol.v r)) ∧
    LocalEquation R sol.v (deriv sol.v) (fun r => -positivePower q (sol.u r)) := by
  constructor
  · apply localEquation_of_classical (fun r hr => sol.smooth_u r ⟨hr.1,hr.2.trans_lt hR⟩)
      (((positivePower_continuous hp).comp_continuousOn
        (sol.continuous_v.mono (fun _ ht => ⟨ht.1,ht.2.trans hR.le⟩))).neg)
    exact fun r hr => sol.equation_u r ⟨hr.1,hr.2.trans hR⟩
  · apply localEquation_of_classical (fun r hr => sol.smooth_v r ⟨hr.1,hr.2.trans_lt hR⟩)
      (((positivePower_continuous hq).comp_continuousOn
        (sol.continuous_u.mono (fun _ ht => ⟨ht.1,ht.2.trans hR.le⟩))).neg)
    exact fun r hr => sol.equation_v r ⟨hr.1,hr.2.trans hR⟩

theorem LocalEquation.congr_source {R : ℝ} {w dw f g : ℝ → ℝ}
    (h : LocalEquation R w dw f) (he : ∀ r ∈ Icc 0 R, g r=f r) :
    LocalEquation R w dw g where
  continuous := h.continuous
  continuous_slope := h.continuous_slope
  continuous_source := h.continuous_source.congr he
  derivative := h.derivative
  equation := by
    intro r hr
    rw [he r ⟨hr.1.le,hr.2.le⟩]
    exact h.equation r hr

theorem LocalEquation.scale {R t : ℝ} {w dw f : ℝ → ℝ}
    (h : LocalEquation (t*R) w dw f) (A : ℝ) (ht : 0 < t) :
    LocalEquation R (fun r => A*w (t*r)) (fun r => A*t*dw (t*r))
      (fun r => A*t^2*f (t*r)) := by
  have hm : MapsTo (fun r : ℝ => t*r) (Icc 0 R) (Icc 0 (t*R)) :=
    fun r hr => ⟨mul_nonneg ht.le hr.1,mul_le_mul_of_nonneg_left hr.2 ht.le⟩
  have hc : ContinuousOn (fun r : ℝ => t*r) (Icc 0 R) := continuousOn_const.mul continuousOn_id
  refine ⟨continuousOn_const.mul (h.continuous.comp hc hm),
    continuousOn_const.mul (h.continuous_slope.comp hc hm),
    continuousOn_const.mul (h.continuous_source.comp hc hm),?_,?_⟩
  · intro r hr
    convert! ((h.derivative (t*r) (hm hr)).comp r ((hasDerivAt_id r).const_mul t)).const_mul A using 1
    simp only [mul_one]
    ring
  · intro r hr
    convert! ((h.equation (t*r) ⟨mul_pos ht hr.1,mul_lt_mul_of_pos_left hr.2 ht⟩).comp r
      ((hasDerivAt_id r).const_mul t)).const_mul (A*t) using 1
    simp only [mul_one]
    field_simp [ht.ne',hr.1.ne']

end DiskRadialFamily
#print axioms DiskRadialFamily.profileOfPlanar
#print axioms DiskRadialFamily.DiskProfile.local_equations
#print axioms DiskRadialFamily.LocalEquation.scale

