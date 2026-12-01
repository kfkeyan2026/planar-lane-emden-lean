import NecessaryLocalSourceConvergence
import LinearPoissonClassicalLimit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE RadialPower RadialPower.ProjectedLinear RadialPower.LocalDefects

/-- Positive-part sources converge on each compact ball solely from
the diverging exponent and locally uniform actual field convergence. -/
theorem power_source_locally_uniform {p : ℕ→ℝ} {v : ℕ→Plane→ℝ} {V : Plane→ℝ}
    (hpt : Tendsto p atTop atTop) (hV : Continuous V)
    (hv : ∀R:ℝ,TendstoUniformlyOn v V atTop (closedBall 0 R)) :
    ∀R:ℝ,TendstoUniformlyOn (fun n y=>powerSource (p n) (v n y))
      (fun y=>Real.exp (V y)) atTop (closedBall 0 R) := by
  intro R
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Plane) R).exists_bound_of_continuousOn hV.continuousOn
  have hVB : ∀y∈closedBall (0:Plane) R,|V y|≤|B| := by
    intro y hy
    exact (hB y hy).trans (le_abs_self B)
  have hclose : ∀ε>0,∀ᶠn in atTop,∀y∈closedBall (0:Plane) R,|v n y-V y|<ε := by
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hv R) ε hε] with n hn y hy
    simpa only [Real.dist_eq,abs_sub_comm] using hn y hy
  have hbase : ∀ᶠn in atTop,∀y∈closedBall (0:Plane) R,0≤1+v n y/p n := by
    filter_upwards [hclose 1 (by norm_num),hpt.eventually_gt_atTop (|B|+1)] with n hn hp y hy
    have hpn : 0<p n := by linarith [abs_nonneg B]
    have hval : |v n y|≤|B|+1 := by
      have hh := abs_add_le (v n y-V y) (V y)
      rw [sub_add_cancel] at hh
      linarith [hn y hy,hVB y hy]
    have hh : -1≤v n y/p n := (le_div_iff₀ hpn).mpr (by linarith [(abs_le.mp hval).1])
    linarith
  have hsrc := local_ordinary_power_source_convergence (abs_nonneg B) hVB hpt hbase hclose
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hsrc ε hε,hbase] with n hn hb y hy
  simpa only [powerSource,max_eq_left (hb y hy),Real.dist_eq,abs_sub_comm] using hn y hy

/-- The same local C¹ limits of the actual Lane–Emden sources are
classical C² solutions of the entire limiting coupled exponential PDE.
The limiting equation and C² regularity are conclusions. -/
theorem semilinear_local_uniform_limit_classical
    (p q : ℕ→ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (u v : ℕ→Plane→ℝ) {U V : Plane→ℝ} (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (hu : ∀R:ℝ,TendstoUniformlyOn u U atTop (closedBall 0 R))
    (hv : ∀R:ℝ,TendstoUniformlyOn v V atTop (closedBall 0 R))
    (hreg : ∀R>0,∀ᶠn in atTop,
      ContDiffOn ℝ 2 (u n) (ball 0 (2*R)) ∧ ContDiffOn ℝ 2 (v n) (ball 0 (2*R)) ∧
      AEStronglyMeasurable (fun y=>powerSource (p n) (v n y)) (volume.restrict (ball 0 R)) ∧
      AEStronglyMeasurable (fun y=>powerSource (q n) (u n y)) (volume.restrict (ball 0 R)) ∧
      (∀y∈ball (0:Plane) R,-Laplacian.laplacian (u n) y=powerSource (p n) (v n y) ∧
        -Laplacian.laplacian (v n) y=powerSource (q n) (u n y))) :
    ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
      (∀x,-Laplacian.laplacian U x=Real.exp (V x)) ∧
      (∀x,-Laplacian.laplacian V x=Real.exp (U x)) := by
  have hfu := power_source_locally_uniform hpt hV.continuous hv
  have hfv := power_source_locally_uniform hqt hU.continuous hu
  have huc := poisson_local_uniform_limit_classical u (fun n y=>powerSource (p n) (v n y))
    hU.continuous (Real.contDiff_exp.comp hV) hu hfu
    (fun R hR=>(hreg R hR).mono fun _ hn=>⟨hn.1,hn.2.2.1,fun y hy=>(hn.2.2.2.2 y hy).1⟩)
  have hvc := poisson_local_uniform_limit_classical v (fun n y=>powerSource (q n) (u n y))
    hV.continuous (Real.contDiff_exp.comp hU) hv hfv
    (fun R hR=>(hreg R hR).mono fun _ hn=>⟨hn.2.1,hn.2.2.2.1,fun y hy=>(hn.2.2.2.2 y hy).2⟩)
  exact ⟨huc.1,hvc.1,huc.2,hvc.2⟩

end PlanarArxiv.Multicore
