import DiskConcentration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace PlanarPDE

lemma diskTailRatio_log_bound {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Real.log (diskTailRatio ε) ≤ -3*ε^2/4 := by
  have hr := diskTailRatio_range hε hε1
  have hd : 0 < 1-ε^2/4 := by nlinarith
  have h := Real.log_le_sub_one_of_pos hr.1
  apply h.trans
  change (1-ε^2)/(1-ε^2/4)-1 ≤ -3*ε^2/4
  apply (sub_le_iff_le_add).2
  apply (div_le_iff₀ hd).2
  nlinarith [sq_nonneg (ε^2)]

lemma diskTailRatio_power_bound {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hε1 : ε < 1) :
    (diskTailRatio ε)^a ≤ Real.exp (-3*a*ε^2/4) := by
  rw [Real.rpow_def_of_pos (diskTailRatio_range hε hε1).1]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right (diskTailRatio_log_bound hε hε1) ha
  nlinarith

noncomputable def diskShrinkingRadius (m : ℝ) : ℝ := Real.sqrt (8*Real.log m/m)
noncomputable def diskShrinkingEnvelope (m : ℝ) : ℝ := m^(-5:ℝ)/(2*Real.log m)

lemma diskShrinkingRadius_sq {m : ℝ} (hm : 1 < m) :
    (diskShrinkingRadius m)^2 = 8*Real.log m/m := by
  exact Real.sq_sqrt (by positivity [Real.log_pos hm])

lemma diskShrinkingRadius_pos {m : ℝ} (hm : 1 < m) : 0 < diskShrinkingRadius m :=
  Real.sqrt_pos.2 (by positivity [Real.log_pos hm])

lemma diskShrinkingEnvelope_eq {m : ℝ} (hm : 1 < m) :
    4/(diskShrinkingRadius m)^2 * Real.exp (-3*m*(diskShrinkingRadius m)^2/4) =
      diskShrinkingEnvelope m := by
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  have hlog : 0 < Real.log m := Real.log_pos hm
  rw [diskShrinkingRadius_sq hm]
  have he : -3*m*(8*Real.log m/m)/4 = Real.log m*(-6) := by field_simp; ring
  rw [he,←Real.rpow_def_of_pos hm0]
  have hid : m^(-6:ℝ)*m = m^(-5:ℝ) := by
    have h := Real.rpow_add_one hm0.ne' (-6:ℝ)
    simpa only [show (-6:ℝ)+1=-5 by norm_num] using h.symm
  change 4/(8*Real.log m/m)*m^(-6:ℝ)=m^(-5:ℝ)/(2*Real.log m)
  field_simp
  nlinarith [hid]

theorem Solution.disk_shrinking_tail_u {p q a : ℝ} (s : Solution unitDisk p q)
    (hp : 0 ≤ p) (ha : 1 < a) (haSmall : diskShrinkingRadius a < 1)
    (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v) :
    (∫ x in Metric.ball (0:Plane) 1 \ Metric.ball 0 (diskShrinkingRadius a), (s.u x)^a) /
      (∫ x in Metric.ball (0:Plane) 1, (s.u x)^a) ≤ diskShrinkingEnvelope a := by
  have ha0 := lt_trans zero_lt_one ha
  have hε := diskShrinkingRadius_pos ha
  calc
    _ ≤ 4/(diskShrinkingRadius a)^2*(diskTailRatio (diskShrinkingRadius a))^a :=
      (s.disk_power_tail_u hp ha0 hε haSmall hru hrv).2
    _ ≤ 4/(diskShrinkingRadius a)^2*Real.exp (-3*a*(diskShrinkingRadius a)^2/4) :=
      mul_le_mul_of_nonneg_left (diskTailRatio_power_bound ha0.le hε haSmall) (by positivity)
    _ = _ := diskShrinkingEnvelope_eq ha

lemma diskShrinkingRadius_tendsto_zero : Tendsto diskShrinkingRadius atTop (𝓝 0) := by
  change Tendsto (fun m : ℝ => Real.sqrt (8*Real.log m/m)) atTop (𝓝 0)
  have h : Tendsto (fun m : ℝ => 8*Real.log m/m) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_div_assoc,id_eq] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 8
  simpa only [diskShrinkingRadius,Function.comp_def,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp h

lemma diskShrinkingRadius_eventually_lt_one : ∀ᶠ m : ℝ in atTop, diskShrinkingRadius m < 1 :=
  diskShrinkingRadius_tendsto_zero.eventually_lt_const zero_lt_one

lemma diskShrinkingEnvelope_tendsto_zero : Tendsto diskShrinkingEnvelope atTop (𝓝 0) := by
  have hp : Tendsto (fun m : ℝ => m^(-5:ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<5)
  have hd : Tendsto (fun m : ℝ => 2*Real.log m) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<2)).2 Real.tendsto_log_atTop
  exact hp.div_atTop hd

theorem disk_shrinking_tail_tendsto_u {p q a : ℕ → ℝ}
    (s : ∀ n, Solution unitDisk (p n) (q n))
    (hp : ∀ n, 0 ≤ p n) (haTop : Tendsto a atTop atTop)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v) :
    Tendsto (fun n =>
      (∫ x in Metric.ball (0:Plane) 1 \ Metric.ball 0 (diskShrinkingRadius (a n)), ((s n).u x)^(a n)) /
      (∫ x in Metric.ball (0:Plane) 1, ((s n).u x)^(a n))) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [haTop.eventually_gt_atTop 1] with n hn
    have ha0 := lt_trans zero_lt_one hn
    apply div_nonneg _ ((s n).disk_power_mass_positive_u (hp n) ha0 (hru n) (hrv n)).le
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)] with x hx
    exact Real.rpow_nonneg ((s n).positive_u x hx.1).le _
  · filter_upwards [haTop.eventually_gt_atTop 1,
      haTop.eventually diskShrinkingRadius_eventually_lt_one] with n hn hsmall
    exact (s n).disk_shrinking_tail_u (hp n) hn hsmall (hru n) (hrv n)
  · exact diskShrinkingEnvelope_tendsto_zero.comp haTop

end PlanarPDE

#print axioms PlanarPDE.diskTailRatio_log_bound
#print axioms PlanarPDE.Solution.disk_shrinking_tail_u
#print axioms PlanarPDE.disk_shrinking_tail_tendsto_u
