import DiskLogMomentLower
import DiskOuterFields

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace PlanarPDE

lemma diskShrinkingRadius_log {m : ℝ} (hm : 1 < m) :
    Real.log (1/diskShrinkingRadius m) = (Real.log m-Real.log (Real.log m)-Real.log 8)/2 := by
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  have hl : 0 < Real.log m := Real.log_pos hm
  rw [one_div,Real.log_inv,diskShrinkingRadius,Real.log_sqrt (by positivity),
    Real.log_div (by positivity) hm0.ne',Real.log_mul (by norm_num) hl.ne']
  ring

lemma diskShrinkingRadius_log_ratio_tendsto :
    Tendsto (fun m : ℝ => Real.log (1/diskShrinkingRadius m)/Real.log m) atTop (𝓝 (1/2:ℝ)) := by
  have hll : Tendsto (fun m : ℝ => Real.log (Real.log m)/Real.log m) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have hc : Tendsto (fun m : ℝ => Real.log 8/Real.log m) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.const_div_atTop (Real.log 8)
  have hlim : Tendsto (fun m : ℝ => 1/2-(Real.log (Real.log m)/Real.log m+Real.log 8/Real.log m)/2)
      atTop (𝓝 (1/2:ℝ)) := by
    simpa only [zero_add,zero_div,sub_zero] using tendsto_const_nhds.sub ((hll.add hc).div_const 2)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with m hm
  rw [diskShrinkingRadius_log hm]
  have hn := (Real.log_pos hm).ne'
  field_simp
  ring

noncomputable def diskMomentCoefficient (m : ℝ) : ℝ :=
  (1-diskShrinkingEnvelope m)*(Real.log (1/diskShrinkingRadius m)/Real.log m)

lemma diskMomentCoefficient_tendsto : Tendsto diskMomentCoefficient atTop (𝓝 (1/2:ℝ)) := by
  change Tendsto (fun m : ℝ => (1-diskShrinkingEnvelope m)*
    (Real.log (1/diskShrinkingRadius m)/Real.log m)) atTop (𝓝 (1/2:ℝ))
  simpa only [sub_zero,one_mul] using
    ((tendsto_const_nhds (x := (1:ℝ))).sub diskShrinkingEnvelope_tendsto_zero).mul diskShrinkingRadius_log_ratio_tendsto

/-- The original (1/2-o(1))*log p lower estimate, with an explicit scalar
coefficient converging to 1/2 rather than a postulated asymptotic input. -/
theorem disk_moment_growth_u {p q : ℕ → ℝ}
    (s : ∀ n, Solution unitDisk (p n) (q n))
    (hpTop : Tendsto p atTop atTop) (hq : ∀ n, 0 ≤ q n)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v)
    {e : Plane} (he : ‖e‖=1) :
    Tendsto (fun n => diskMomentCoefficient (p n)) atTop (𝓝 (1/2:ℝ)) ∧
    (∀ᶠ n in atTop, diskMomentCoefficient (p n)*Real.log (p n) ≤
      (s n).u 0/radialMass (fun t => (rayProfile (s n).v e t)^(p n)) 1) := by
  refine ⟨diskMomentCoefficient_tendsto.comp hpTop,?_⟩
  filter_upwards [hpTop.eventually_gt_atTop 1,hpTop.eventually diskShrinkingRadius_eventually_lt_one] with n hn hsmall
  have hb := (s n).disk_shrinking_log_moment_lower_u hn (hq n) (hru n) (hrv n) he hsmall
  have hlog := (Real.log_pos hn).ne'
  simpa only [diskMomentCoefficient,mul_assoc,div_mul_cancel₀ _ hlog] using hb

theorem disk_center_over_mass_tendsto_atTop_u {p q : ℕ → ℝ}
    (s : ∀ n, Solution unitDisk (p n) (q n))
    (hpTop : Tendsto p atTop atTop) (hq : ∀ n, 0 ≤ q n)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v)
    {e : Plane} (he : ‖e‖=1) :
    Tendsto (fun n => (s n).u 0/radialMass (fun t => (rayProfile (s n).v e t)^(p n)) 1)
      atTop atTop := by
  have h := disk_moment_growth_u s hpTop hq hru hrv he
  have hlog := Real.tendsto_log_atTop.comp hpTop
  have hprod := Filter.Tendsto.pos_mul_atTop (by norm_num : (0:ℝ)<1/2) h.1 hlog
  exact tendsto_atTop_mono' atTop h.2 hprod

end PlanarPDE

#print axioms PlanarPDE.diskMomentCoefficient_tendsto
#print axioms PlanarPDE.disk_moment_growth_u
#print axioms PlanarPDE.disk_center_over_mass_tendsto_atTop_u
