import PaperIdentificationCoefficientDecay

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
local notation "Plane" => PlanarPDE.Plane

/-- True averaged finite-power slopes converge locally to the exponential
coefficient when both endpoint profiles do. The spatial coefficient may
be discontinuous on the boundary of its growing support. -/
theorem truncatedMeanSlope_locally_uniform_of_slopes {p R:ℕ→ℝ} {b a:ℕ→Plane→ℝ} {V:Plane→ℝ}
    (hpt:Tendsto p atTop atTop) (hRt:Tendsto R atTop atTop)
    (hdb:∀r:ℝ,TendstoUniformlyOn (fun n y=>(max (1+b n y/p n) 0)^(p n-1))
      (fun y=>Real.exp (V y)) atTop (closedBall 0 r))
    (hda:∀r:ℝ,TendstoUniformlyOn (fun n y=>(max (1+a n y/p n) 0)^(p n-1))
      (fun y=>Real.exp (V y)) atTop (closedBall 0 r)) :
    ∀r:ℝ,TendstoUniformlyOn (fun n=>truncatedMeanSlope (p n) (R n) (b n) (a n))
      (fun y=>Real.exp (V y)) atTop (closedBall 0 r) := by
  intro r
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hpt.eventually_gt_atTop 1,hRt.eventually_gt_atTop r,
    Metric.tendstoUniformlyOn_iff.mp (hdb r) ε hε,
    Metric.tendstoUniformlyOn_iff.mp (hda r) ε hε] with n hp hR hb ha y hy
  have hyR : y∈ball (0:Plane) (R n) := (mem_closedBall.mp hy).trans_lt hR
  have h1 : |(max (1+b n y/p n) 0)^(p n-1)-Real.exp (V y)|<ε := by
    simpa only [Real.dist_eq,abs_sub_comm] using hb y hy
  have h2 : |(max (1+a n y/p n) 0)^(p n-1)-Real.exp (V y)|<ε := by
    simpa only [Real.dist_eq,abs_sub_comm] using ha y hy
  have he := (normalizedMeanSlope_error hp (b n y) (a n y) (Real.exp (V y))).trans_lt (max_lt h1 h2)
  simpa only [truncatedMeanSlope,indicator_of_mem hyR,Real.dist_eq,abs_sub_comm] using he

theorem truncatedMeanSlope_locally_uniform {p R:ℕ→ℝ} {b a:ℕ→Plane→ℝ} {V:Plane→ℝ}
    (hpt:Tendsto p atTop atTop) (hRt:Tendsto R atTop atTop) (hV:Continuous V)
    (hb:∀r:ℝ,TendstoUniformlyOn b V atTop (closedBall 0 r))
    (ha:∀r:ℝ,TendstoUniformlyOn a V atTop (closedBall 0 r)) :
    ∀r:ℝ,TendstoUniformlyOn (fun n=>truncatedMeanSlope (p n) (R n) (b n) (a n))
      (fun y=>Real.exp (V y)) atTop (closedBall 0 r) :=
  truncatedMeanSlope_locally_uniform_of_slopes hpt hRt
    (power_source_derivative_locally_uniform hpt hV hb)
    (power_source_derivative_locally_uniform hpt hV ha)

/-- Combining the actual logarithmic bound with the genuine radial
derivative decay supplies the global domination required by the log
inverse theorem. Neither endpoint's difference is assumed small. -/
theorem truncatedMeanSlope_uniform_decay {p R:ℕ→ℝ} {b a:ℕ→Plane→ℝ}
    (hpt:Tendsto p atTop atTop) {m m₀ C B:ℝ}
    (hm:m < m₀) (hC:0≤C) (hB:0≤B)
    (ha:∀ᶠn in atTop,∀y∈ball (0:Plane) (R n),a n y≤C-m₀*Real.log (1+‖y‖))
    (hb:∀ᶠn in atTop,∀y∈ball (0:Plane) (R n),
      (max (1+b n y/p n) 0)^(p n-1)≤B*(1+‖y‖)^(-m)) :
    ∃D>0,∀ᶠn in atTop,∀y,
      0≤truncatedMeanSlope (p n) (R n) (b n) (a n) y ∧
      |truncatedMeanSlope (p n) (R n) (b n) (a n) y|≤D*(1+‖y‖)^(-m) := by
  refine ⟨Real.exp C+B,by positivity,?_⟩
  filter_upwards [eventual_slope_margin hpt hm,ha,hb] with n hn ha hb
  apply truncatedMeanSlope_decay hn.1 (by positivity) m (b n) (a n)
  · intro y hy
    exact (hb y hy).trans (mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos C])
      (Real.rpow_nonneg (by positivity) _))
  · intro y hy
    exact (slope_decay_of_log hn.1 hC (norm_nonneg y) hn.2 (ha y hy)).trans
      (mul_le_mul_of_nonneg_right (by linarith)
        (Real.rpow_nonneg (by positivity) _))

end PlanarArxiv.Multicore
