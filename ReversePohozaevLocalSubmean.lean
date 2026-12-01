import ReversePohozaevHarmonicDiskSubmean
import ReversePohozaevNewtonTransport
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory Real
open scoped Topology ContDiff Interval
namespace RadialPower.ReversePohozaev
theorem harmonic_exp_circle_submean_local
    {h : ℂ → ℝ}
    (hc : Continuous h) (x : ℂ)
    (hh : InnerProductSpace.HarmonicOnNhd h (Metric.closedBall x 1))
    (r : ℝ) (hr0 : 0≤r) (hr1 : r≤1) :
    (2 * Real.pi) * Real.exp (h x) ≤
      ∫ θ in -Real.pi..Real.pi, Real.exp (h (circleMap x r θ)) := by
  have hm : Real.circleAverage h x r = h x :=
    (hh.mono (Metric.closedBall_subset_closedBall (by simpa only [abs_of_nonneg hr0] using hr1))).circleAverage_eq
  have hshift :
      Real.circleAverage h x r =
        (∫ θ in -Real.pi..Real.pi, h (circleMap x r θ)) /
          (2 * Real.pi) := by
    rw [Real.circleAverage_eq_integral_add (-Real.pi)]
    have htrans := intervalIntegral.integral_comp_add_right
      (fun t => h (circleMap x r t)) (-Real.pi)
      (a := 0) (b := 2 * Real.pi)
    rw [htrans]
    have hend : 2 * Real.pi + -Real.pi = Real.pi := by ring
    simp only [zero_add, hend, smul_eq_mul]
    ring
  have hmean :
      (∫ θ in -Real.pi..Real.pi, h (circleMap x r θ)) /
        (2 * Real.pi) = h x := hshift.symm.trans hm
  have hj := interval_exp_mean_le
    (hc.comp (by fun_prop : Continuous (circleMap x r))).continuousOn
    (show -Real.pi < Real.pi by linarith [Real.pi_pos])
  simp only [Function.comp_def, sub_neg_eq_add, ← two_mul] at hj
  rw [hmean] at hj
  have hd : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hb := (le_div_iff₀ hd).mp hj
  simpa only [mul_comm] using hb

theorem harmonic_exp_disk_submean_local
    {h : ℂ → ℝ}
    (hc : Continuous h) (x : ℂ)
    (hh : InnerProductSpace.HarmonicOnNhd h (Metric.closedBall x 1)) :
    Real.pi * Real.exp (h x) ≤
      ∫ y in Metric.closedBall x 1, Real.exp (h y) := by
  have he : Continuous (fun y => Real.exp (h y)) :=
    Real.continuous_exp.comp hc
  let angular : ℝ → ℝ :=
    fun r => ∫ θ in -Real.pi..Real.pi, Real.exp (h (circleMap x r θ))
  have ha : Continuous angular := by
    unfold angular
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous <;> fun_prop
  have hl : IntervalIntegrable
      (fun r : ℝ => r * ((2 * Real.pi) * Real.exp (h x)))
      volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hr : IntervalIntegrable (fun r : ℝ => r * angular r)
      volume 0 1 := (continuous_id.mul ha).intervalIntegrable 0 1
  have hb := intervalIntegral.integral_mono_on
    (by norm_num : (0 : ℝ) ≤ 1) hl hr
    (fun r hr => mul_le_mul_of_nonneg_left
      (harmonic_exp_circle_submean_local hc x hh r hr.1 hr.2) hr.1)
  have hv :
      (∫ r in (0 : ℝ)..1,
        r * ((2 * Real.pi) * Real.exp (h x))) =
        Real.pi * Real.exp (h x) := by
    rw [intervalIntegral.integral_mul_const]
    norm_num
    ring
  rw [hv] at hb
  rw [complex_translated_disk_polar_submean_aux he x]
  exact hb


open SignedGreen Metric InnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem plane_harmonic_exp_disk_submean_local {h : E→ℝ}
    (hc : Continuous h) (x : E)
    (hh : HarmonicOnNhd h (closedBall x 1)) :
    Real.pi * Real.exp (h x) ≤ ∫y in closedBall x 1,Real.exp (h y) := by
  have hC : Continuous (fun z:ℂ=>h (planeComplex.symm z)) := hc.comp planeComplex.symm.continuous
  have hH : HarmonicOnNhd (fun z:ℂ=>h (planeComplex.symm z)) (closedBall (planeComplex x) 1) := by
    intro z hz
    apply planeComplex_harmonicAt
    apply hh
    simpa only [mem_closedBall,←planeComplex.symm.dist_map,
      LinearIsometryEquiv.symm_apply_apply] using hz
  have hb := harmonic_exp_disk_submean_local hC (planeComplex x) hH
  have he := planeComplex.measurePreserving.integral_comp
    planeComplex.toHomeomorph.measurableEmbedding
    ((closedBall (planeComplex x) 1).indicator (fun z=>Real.exp (h (planeComplex.symm z))))
  have heq : (fun y:E=>(closedBall (planeComplex x) 1).indicator
      (fun z=>Real.exp (h (planeComplex.symm z))) (planeComplex y)) =
      (closedBall x 1).indicator (fun y=>Real.exp (h y)) := by
    funext y
    have hm : planeComplex y∈closedBall (planeComplex x) 1 ↔ y∈closedBall x 1 := by
      simp only [mem_closedBall,planeComplex.dist_map]
    by_cases hy : y∈closedBall x 1
    · simp only [indicator_of_mem hy,indicator_of_mem (hm.mpr hy),
        LinearIsometryEquiv.symm_apply_apply]
    · simp only [indicator_of_notMem hy,indicator_of_notMem (mt hm.mp hy)]
  rw [heq,integral_indicator isClosed_closedBall.measurableSet,
    integral_indicator isClosed_closedBall.measurableSet] at he
  simpa only [LinearIsometryEquiv.symm_apply_apply,←he] using hb

end RadialPower.ReversePohozaev

