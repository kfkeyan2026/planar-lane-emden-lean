import PaperIdentificationMeanSlope

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open RadialPower RadialPower.Residual
local notation "Plane" => PlanarPDE.Plane

theorem power_source_slope_le_exp {p:ℝ} (hp:1<p) (z:ℝ) :
    (max (1+z/p) 0)^(p-1)≤Real.exp (((p-1)/p)*z) := by
  have hp0 : p≠0 := by linarith
  have hp1 : p-1≠0 := by linarith
  have he : 1+(((p-1)/p)*z)/(p-1)=1+z/p := by field_simp
  have hh := powerSource_le_exp (show 0<p-1 by linarith) (((p-1)/p)*z)
  simpa only [powerSource,he] using hh

/-- A strict logarithmic slope margin survives the finite-exponent
derivative p-1. No lower bound on the argument is required. -/
theorem slope_decay_of_log {p C m m₀ r z:ℝ} (hp:1<p) (hC:0≤C) (hr:0≤r)
    (hm:m≤((p-1)/p)*m₀) (hz:z≤C-m₀*Real.log (1+r)) :
    (max (1+z/p) 0)^(p-1)≤Real.exp C*(1+r)^(-m) := by
  have hc0 : 0≤(p-1)/p := div_nonneg (by linarith) (by linarith)
  have hc1 : (p-1)/p≤1 := (div_le_iff₀ (by linarith : 0<p)).mpr (by linarith)
  have hl : 0≤Real.log (1+r) := Real.log_nonneg (by linarith)
  have hu := mul_le_mul_of_nonneg_left hz hc0
  have hCC := mul_le_mul_of_nonneg_right hc1 hC
  have hmL := mul_le_mul_of_nonneg_right hm hl
  have he : ((p-1)/p)*z≤C-m*Real.log (1+r) := by nlinarith
  apply (power_source_slope_le_exp hp z).trans
  calc
    Real.exp (((p-1)/p)*z)≤Real.exp (C-m*Real.log (1+r)) := Real.exp_le_exp.mpr he
    _=Real.exp C*(1+r)^(-m) := by
      rw [Real.rpow_def_of_pos (by linarith : 0<1+r),←Real.exp_add]
      congr 1
      ring

theorem eventual_slope_margin {p:ℕ→ℝ} (hp:Tendsto p atTop atTop)
    {m m₀:ℝ} (hm:m < m₀) : ∀ᶠn in atTop,1<p n ∧ m≤((p n-1)/p n)*m₀ := by
  have ht : Tendsto (fun n=>(p n-1)/p n) atTop (𝓝 (1:ℝ)) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (hp.const_div_atTop 1)
    apply (show Tendsto (fun n=>1-1/p n) atTop (𝓝 (1:ℝ)) by simpa using h).congr'
    filter_upwards [hp.eventually_gt_atTop 1] with n hn
    field_simp [show p n≠0 by linarith]
  have ht' : Tendsto (fun n=>((p n-1)/p n)*m₀) atTop (𝓝 m₀) := by
    simpa only [one_mul] using ht.mul_const m₀
  filter_upwards [hp.eventually_gt_atTop 1,ht'.eventually (Ioi_mem_nhds hm)] with n hn hm
  exact ⟨hn,hm.le⟩

def truncatedMeanSlope (p R:ℝ) (b a:Plane→ℝ) : Plane→ℝ :=
  (ball (0:Plane) R).indicator (fun y=>normalizedMeanSlope p (b y) (a y))

theorem truncatedMeanSlope_integrable {p R:ℝ} (hp:1<p) {b a:Plane→ℝ}
    (hb:ContinuousOn b (closedBall 0 R)) (ha:ContinuousOn a (closedBall 0 R)) :
    Integrable (truncatedMeanSlope p R b a) := by
  apply (integrable_indicator_iff measurableSet_ball).mpr
  exact (((normalizedMeanSlope_continuous hp).comp_continuousOn (hb.prodMk ha)).integrableOn_compact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

theorem truncatedMeanSlope_decay {p R C:ℝ} (hp:1<p) (hC:0≤C) (m:ℝ) (b a:Plane→ℝ)
    (hb:∀y∈ball (0:Plane) R,(max (1+b y/p) 0)^(p-1)≤C*(1+‖y‖)^(-m))
    (ha:∀y∈ball (0:Plane) R,(max (1+a y/p) 0)^(p-1)≤C*(1+‖y‖)^(-m)) :
    ∀y,0≤truncatedMeanSlope p R b a y ∧
      |truncatedMeanSlope p R b a y|≤C*(1+‖y‖)^(-m) := by
  intro y
  by_cases hy:y∈ball (0:Plane) R
  · simp only [truncatedMeanSlope,indicator_of_mem hy]
    have hn := normalizedMeanSlope_nonnegative hp (b y) (a y)
    exact ⟨hn,by rw [abs_of_nonneg hn]; exact (normalizedMeanSlope_sandwich hp _ _).2.trans (max_le (hb y hy) (ha y hy))⟩
  · simp only [truncatedMeanSlope,indicator_of_notMem hy,abs_zero]
    exact ⟨le_rfl,mul_nonneg hC (Real.rpow_nonneg (by positivity) _)⟩

theorem truncatedMeanSlope_source_identity {p R:ℝ} (hp:1<p) (b a:Plane→ℝ) :
    ∀y∈ball (0:Plane) R,truncatedMeanSlope p R b a y*(a y-b y)=
      powerSource p (a y)-powerSource p (b y) := by
  intro y hy
  rw [truncatedMeanSlope,indicator_of_mem hy]
  exact normalizedMeanSlope_mul hp _ _

end PlanarArxiv.Multicore
