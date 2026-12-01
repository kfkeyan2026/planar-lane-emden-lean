import DiskRadialMass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace PlanarRadial

lemma radial_green_error_bound {F w : ℝ → ℝ} {ε δ r : ℝ}
    (hε : 0 < ε) (hr : r ∈ Icc ε 1) (hδ : 0 ≤ δ)
    (hc : ContinuousOn F (Icc ε 1))
    (hgreen : w r = ∫ t in r..1, F t/t)
    (hdefect : ∀ t ∈ Icc ε 1, 0 ≤ 1-F t/F 1 ∧ 1-F t/F 1 ≤ δ) :
    |Real.log (1/r)-w r/F 1| ≤ δ/ε := by
  have hr0 : 0 < r := hε.trans_le hr.1
  have hint1 : IntervalIntegrable (fun t : ℝ => 1/t) volume r 1 :=
    (continuousOn_const.div continuousOn_id (fun t ht => (hr0.trans_le ht.1).ne')).intervalIntegrable_of_Icc hr.2
  have hintF : IntervalIntegrable (fun t => F t/t/F 1) volume r 1 :=
    ((hc.mono (fun t ht => ⟨hr.1.trans ht.1,ht.2⟩)).div continuousOn_id
      (fun t ht => (hr0.trans_le ht.1).ne') |>.div_const (F 1)).intervalIntegrable_of_Icc hr.2
  have heq : Real.log (1/r)-w r/F 1 = ∫ t in r..1, (1-F t/F 1)/t := by
    rw [←integral_one_div_of_pos hr0 zero_lt_one,hgreen,←intervalIntegral.integral_div,
      ←intervalIntegral.integral_sub hint1 hintF]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [heq]
  have hb : ‖∫ t in r..1, (1-F t/F 1)/t‖ ≤ δ/ε*|1-r| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht' : t ∈ Icc r 1 := by
      rw [uIoc_of_le hr.2] at ht
      exact Ioc_subset_Icc_self ht
    have hte : ε ≤ t := hr.1.trans ht'.1
    have hd := hdefect t ⟨hte,ht'.2⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hd.1 (hε.le.trans hte))]
    exact (div_le_div_of_nonneg_right hd.2 (hε.le.trans hte)).trans
      (div_le_div_of_nonneg_left hδ hε hte)
  have hlen : |1-r| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.2 hr.2)]; linarith
  have hb' : |∫ t in r..1, (1-F t/F 1)/t| ≤ δ/ε*|1-r| := by
    simpa only [Real.norm_eq_abs] using hb
  exact hb'.trans
    (mul_le_of_le_one_right (div_nonneg hδ hε.le) hlen)

end PlanarRadial

namespace PlanarPDE

theorem Solution.disk_outer_value_bound_u {p q ε r : ℝ} (s : Solution unitDisk p q)
    (hp : 0 < p) (hq : 0 ≤ q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖=1) (hε : 0 < ε) (hε1 : ε < 1) (hr : r ∈ Icc ε 1) :
    |Real.log (1/r)-rayProfile s.u e r /
      radialMass (fun t => (rayProfile s.v e t)^p) 1| ≤
      (4/ε^2*(diskTailRatio ε)^p)/ε := by
  have hθ : 0 < diskTailRatio ε := (diskTailRatio_range hε hε1).1
  apply radial_green_error_bound hε hr (mul_nonneg (by positivity) (Real.rpow_nonneg hθ.le p))
    ((radialMass_continuousOn (s.disk_source_profile_continuous_u hp.le he)).mono
      (fun t ht => ⟨hε.le.trans ht.1,ht.2⟩))
    (s.disk_green_u hp.le hru hrv he ⟨hε.trans_le hr.1,hr.2⟩)
  intro t ht
  exact s.exchange.disk_radial_mass_defect_bounds_u hq hp hrv hru he hε hε1 ht

theorem Solution.disk_profile_derivWithin_u {p q ε r : ℝ} (s : Solution unitDisk p q)
    (hp : 0 ≤ p) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖=1) (hε : 0 < ε) (hε1 : ε < 1) (hr : r ∈ Icc ε 1) :
    derivWithin (rayProfile s.u e) (Icc ε 1) r =
      -radialMass (fun t => (rayProfile s.v e t)^p) r / r := by
  have hd : HasDerivWithinAt (rayProfile s.u e)
      (-radialMass (fun t => (rayProfile s.v e t)^p) r/r) (Icc ε 1) r := by
    by_cases hr1 : r = 1
    · subst r
      simpa only [div_one] using (s.disk_boundary_flux_u hp hru hrv he).mono Icc_subset_Iic_self
    · have hri : r ∈ Ioo 0 1 := ⟨hε.trans_le hr.1,lt_of_le_of_ne hr.2 hr1⟩
      have hder := ((rayProfile_contDiffAt he s.smooth_u ⟨hri.1.le,hri.2⟩).differentiableAt
        (by norm_num)).hasDerivAt
      have hflux := s.disk_flux_u hp hru hrv he ⟨hri.1.le,hri.2⟩
      have hid : deriv (rayProfile s.u e) r = -radialMass (fun t => (rayProfile s.v e t)^p) r/r := by
        exact (eq_div_iff hri.1.ne').2 (by simpa only [mul_comm] using hflux)
      rw [hid] at hder
      exact hder.hasDerivWithinAt
  exact hd.derivWithin (uniqueDiffOn_Icc hε1 r hr)

theorem Solution.disk_profile_C1_u {p q ε : ℝ} (s : Solution unitDisk p q)
    (hp : 0 ≤ p) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖=1) (hε : 0 < ε) (hε1 : ε < 1) :
    ContDiffOn ℝ 1 (rayProfile s.u e) (Icc ε 1) := by
  apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hε1)).2
  constructor
  · intro r hr
    by_cases hr1 : r = 1
    · subst r
      exact ((s.disk_boundary_flux_u hp hru hrv he).mono Icc_subset_Iic_self).differentiableWithinAt
    · exact ((rayProfile_contDiffAt he s.smooth_u
        ⟨(hε.trans_le hr.1).le,lt_of_le_of_ne hr.2 hr1⟩).differentiableAt
        (by norm_num)).differentiableWithinAt
  · have hc : ContinuousOn (fun r => -radialMass (fun t => (rayProfile s.v e t)^p) r/r) (Icc ε 1) :=
      ((radialMass_continuousOn (s.disk_source_profile_continuous_u hp he)).mono
        (fun r hr => ⟨hε.le.trans hr.1,hr.2⟩)).neg.div continuousOn_id
          (fun r hr => (hε.trans_le hr.1).ne')
    apply hc.congr
    intro r hr
    exact s.disk_profile_derivWithin_u hp hru hrv he hε hε1 hr

theorem Solution.disk_outer_derivative_bound_u {p q ε r : ℝ} (s : Solution unitDisk p q)
    (hp : 0 < p) (hq : 0 ≤ q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖=1) (hε : 0 < ε) (hε1 : ε < 1) (hr : r ∈ Icc ε 1) :
    |-1/r-derivWithin (rayProfile s.u e) (Icc ε 1) r /
      radialMass (fun t => (rayProfile s.v e t)^p) 1| ≤
      (4/ε^2*(diskTailRatio ε)^p)/ε := by
  rw [s.disk_profile_derivWithin_u hp.le hru hrv he hε hε1 hr]
  have hb := s.exchange.disk_radial_mass_defect_bounds_u hq hp hrv hru he hε hε1 hr
  simp only [Solution.exchange] at hb
  have hr0 : 0 < r := hε.trans_le hr.1
  have hid : -1/r-(-radialMass (fun t => (rayProfile s.v e t)^p) r/r) /
      radialMass (fun t => (rayProfile s.v e t)^p) 1 =
      -((1-radialMass (fun t => (rayProfile s.v e t)^p) r/
        radialMass (fun t => (rayProfile s.v e t)^p) 1)/r) := by ring
  rw [hid,abs_neg,abs_of_nonneg (div_nonneg hb.1 hr0.le)]
  have hθ : 0 < diskTailRatio ε := (diskTailRatio_range hε hε1).1
  exact (div_le_div_of_nonneg_right hb.2 hr0.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg (by positivity) (Real.rpow_nonneg hθ.le p)) hε hr.1)

/-- Both functions and actual within-interval derivatives converge uniformly,
including the boundary r=1 with its rigorously derived one-sided derivative. -/
theorem disk_outer_fields_C1_uniform_u {p q : ℕ → ℝ}
    (s : ∀ n, Solution unitDisk (p n) (q n))
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 ≤ q n) (hpTop : Tendsto p atTop atTop)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v)
    {e : Plane} (he : ‖e‖=1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    TendstoUniformlyOn (fun n r => rayProfile (s n).u e r /
      radialMass (fun t => (rayProfile (s n).v e t)^(p n)) 1)
      (fun r => Real.log (1/r)) atTop (Icc ε 1) ∧
    TendstoUniformlyOn (fun n r => derivWithin (fun t => rayProfile (s n).u e t /
      radialMass (fun t => (rayProfile (s n).v e t)^(p n)) 1) (Icc ε 1) r)
      (fun r => -1/r) atTop (Icc ε 1) := by
  have ht := diskTailRatio_range hε hε1
  have hpow := (tendsto_rpow_atTop_of_base_lt_one (diskTailRatio ε) (by linarith) ht.2).comp hpTop
  have hlim : Tendsto (fun n => (4/ε^2*(diskTailRatio ε)^(p n))/ε) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div,Function.comp_def] using (hpow.const_mul (4/ε^2)).div_const ε
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    filter_upwards [hlim.eventually_lt_const hδ] with n hn
    intro r hr
    rw [Real.dist_eq]
    exact ((s n).disk_outer_value_bound_u (hp n) (hq n) (hru n) (hrv n) he hε hε1 hr).trans_lt hn
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    filter_upwards [hlim.eventually_lt_const hδ] with n hn
    intro r hr
    rw [Real.dist_eq,derivWithin_div_const]
    exact ((s n).disk_outer_derivative_bound_u (hp n) (hq n) (hru n) (hrv n) he hε hε1 hr).trans_lt hn

theorem disk_outer_fields_C1_uniform_v {p q : ℕ → ℝ}
    (s : ∀ n, Solution unitDisk (p n) (q n))
    (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 < q n) (hqTop : Tendsto q atTop atTop)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v)
    {e : Plane} (he : ‖e‖=1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    TendstoUniformlyOn (fun n r => rayProfile (s n).v e r /
      radialMass (fun t => (rayProfile (s n).u e t)^(q n)) 1)
      (fun r => Real.log (1/r)) atTop (Icc ε 1) ∧
    TendstoUniformlyOn (fun n r => derivWithin (fun t => rayProfile (s n).v e t /
      radialMass (fun t => (rayProfile (s n).u e t)^(q n)) 1) (Icc ε 1) r)
      (fun r => -1/r) atTop (Icc ε 1) :=
  disk_outer_fields_C1_uniform_u (fun n => (s n).exchange) hq hp hqTop hrv hru he hε hε1

end PlanarPDE

#print axioms PlanarPDE.Solution.disk_outer_value_bound_u
#print axioms PlanarPDE.Solution.disk_profile_derivWithin_u
#print axioms PlanarPDE.Solution.disk_profile_C1_u
#print axioms PlanarPDE.Solution.disk_outer_derivative_bound_u
#print axioms PlanarPDE.disk_outer_fields_C1_uniform_u
#print axioms PlanarPDE.disk_outer_fields_C1_uniform_v
