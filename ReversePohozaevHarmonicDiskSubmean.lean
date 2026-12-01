import ReversePohozaevDiskPolar
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Set MeasureTheory Real
open scoped Topology ContDiff Interval

namespace RadialPower.ReversePohozaev

theorem complex_disk_rectangle_submean_aux (f : ℂ → ℝ) {R : ℝ} :
    (∫ z in Metric.closedBall (0 : ℂ) R, f z) =
      ∫ p in Icc (0, -Real.pi) (R, Real.pi),
        p.1 * f (Complex.polarCoord.symm p) := by
  let A : Set ℂ := Metric.closedBall 0 R
  let B : Set (ℝ × ℝ) := Icc 0 R ×ˢ (univ : Set ℝ)
  have hA : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  have hB : MeasurableSet B := measurableSet_Icc.prod MeasurableSet.univ
  rw [← integral_indicator hA, ← Complex.integral_comp_polarCoord_symm]
  have heq :
      (∫ p in polarCoord.target,
        p.1 • A.indicator f (Complex.polarCoord.symm p)) =
      ∫ p in polarCoord.target,
        B.indicator (fun p => p.1 * f (Complex.polarCoord.symm p)) p := by
    apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p hp
    have hp₀ : 0 < p.1 := hp.1
    have he : Complex.polarCoord.symm p ∈ A ↔ p ∈ B := by
      simp [A, B, Metric.mem_closedBall, dist_zero_right,
        abs_of_pos hp₀, hp₀.le]
    by_cases h : p ∈ B
    · simp only [indicator_of_mem (he.mpr h), indicator_of_mem h, smul_eq_mul]
    · simp only [indicator_of_notMem (mt he.mp h),
        indicator_of_notMem h, smul_zero]
  rw [heq, setIntegral_indicator hB]
  have hset :
      polarCoord.target ∩ B =
        Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p
    simp only [polarCoord_target, B, mem_inter_iff, mem_prod,
      mem_Ioi, mem_Icc, mem_univ, and_true, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨⟨hpos, hθ⟩, hrad⟩
      exact ⟨⟨hpos, hrad.2⟩, hθ⟩
    · rintro ⟨hrad, hθ⟩
      exact ⟨⟨hrad.1, hθ⟩, ⟨hrad.1.le, hrad.2⟩⟩
  rw [hset, ← Icc_prod_Icc]
  apply setIntegral_congr_set
  exact Measure.set_prod_ae_eq
    (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))
    (Ioo_ae_eq_Icc (α := ℝ) (μ := volume))

theorem complex_translated_disk_polar_submean_aux
    {f : ℂ → ℝ} (hf : Continuous f) (x : ℂ) :
    (∫ y in Metric.closedBall x 1, f y) =
      ∫ r in (0 : ℝ)..1,
        r * (∫ θ in -Real.pi..Real.pi, f (circleMap x r θ)) := by
  have htranslate :
      (∫ y in Metric.closedBall x 1, f y) =
        ∫ z in Metric.closedBall (0 : ℂ) 1, f (z + x) := by
    rw [← integral_indicator Metric.isClosed_closedBall.measurableSet,
      ← integral_indicator Metric.isClosed_closedBall.measurableSet]
    calc
      (∫ y, (Metric.closedBall x 1).indicator f y) =
          ∫ z, (Metric.closedBall x 1).indicator f (z + x) :=
        (integral_add_right_eq_self
          ((Metric.closedBall x 1).indicator f) x).symm
      _ = ∫ z, (Metric.closedBall (0 : ℂ) 1).indicator
          (fun z => f (z + x)) z := by
        apply integral_congr_ae
        filter_upwards [] with z
        have hm : z + x ∈ Metric.closedBall x 1 ↔
            z ∈ Metric.closedBall (0 : ℂ) 1 := by
          simp [Metric.mem_closedBall, dist_eq_norm]
        by_cases hz : z ∈ Metric.closedBall (0 : ℂ) 1
        · simp [hz, hm.mpr hz]
        · simp [hz, mt hm.mp hz]
  let g : ℝ × ℝ → ℝ :=
    fun p => p.1 * f (Complex.polarCoord.symm p + x)
  have hp : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hg : Continuous g :=
    continuous_fst.mul (hf.comp (hp.add continuous_const))
  have hint :
      IntegrableOn g
        (Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi) :=
    ContinuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc) hg.continuousOn
  have hintProd :
      IntegrableOn g
        (Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    simpa only [← Measure.volume_eq_prod] using hint
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  calc
    (∫ y in Metric.closedBall x 1, f y) =
        ∫ z in Metric.closedBall (0 : ℂ) 1, f (z + x) := htranslate
    _ = ∫ p in Icc (0, -Real.pi) (1, Real.pi), g p :=
      complex_disk_rectangle_submean_aux (fun z => f (z + x))
    _ = ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi, g p := by
      rw [Icc_prod_Icc]
    _ = ∫ r in Icc (0 : ℝ) 1,
        ∫ θ in Icc (-Real.pi) Real.pi, g (r, θ) := by
      simpa only [← Measure.volume_eq_prod] using
        MeasureTheory.setIntegral_prod g hintProd
    _ = ∫ r in (0 : ℝ)..1,
        r * (∫ θ in -Real.pi..Real.pi, f (circleMap x r θ)) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        ← integral_Icc_eq_integral_Ioc]
      apply setIntegral_congr_fun measurableSet_Icc
      intro r _
      dsimp only [g]
      rw [intervalIntegral.integral_of_le hpi,
        ← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Icc
      intro θ _
      have heθ :
          Complex.exp (Complex.I * (θ : ℂ)) =
            Complex.cos (θ : ℂ) + Complex.I * Complex.sin (θ : ℂ) := by
        rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
        ring
      simp [Complex.polarCoord_symm_apply, circleMap, heθ, add_comm, mul_comm]

theorem harmonic_exp_circle_submean_aux
    {h : ℂ → ℝ}
    (hh : InnerProductSpace.HarmonicOnNhd h univ)
    (x : ℂ) (r : ℝ) :
    (2 * Real.pi) * Real.exp (h x) ≤
      ∫ θ in -Real.pi..Real.pi, Real.exp (h (circleMap x r θ)) := by
  have hc : Continuous h := continuousOn_univ.mp hh.continuousOn
  have hm : Real.circleAverage h x r = h x :=
    (hh.mono (by intro z _; exact mem_univ z)).circleAverage_eq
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

theorem harmonic_exp_disk_submean
    {h : ℂ → ℝ}
    (hh : InnerProductSpace.HarmonicOnNhd h univ)
    (x : ℂ) :
    Real.pi * Real.exp (h x) ≤
      ∫ y in Metric.closedBall x 1, Real.exp (h y) := by
  have hc : Continuous h := continuousOn_univ.mp hh.continuousOn
  have he : Continuous (fun y => Real.exp (h y)) :=
    Real.continuous_exp.comp hc
  let angular : ℝ → ℝ :=
    fun r => ∫ θ in -Real.pi..Real.pi, Real.exp (h (circleMap x r θ))
  have ha : Continuous angular := by
    unfold angular
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous <;>
      fun_prop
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
      (harmonic_exp_circle_submean_aux hh x r) hr.1)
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

end RadialPower.ReversePohozaev
