import ReversePohozaevCircularJensen
import ReducedPhysicalDivergence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set MeasureTheory Real
open scoped Topology ContDiff Interval

namespace RadialPower.ReversePohozaev

open RadialPower.ReducedEquations RadialPower.ProjectedLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem actual_complex_disk_rectangle (f : ℂ → ℝ) {R : ℝ} :
    (∫ z in Metric.closedBall (0 : ℂ) R, f z) =
      ∫ p in Icc (0, -Real.pi) (R, Real.pi),
        p.1 * f (Complex.polarCoord.symm p) := by
  let A : Set ℂ := Metric.closedBall 0 R
  let B : Set (ℝ × ℝ) := Icc 0 R ×ˢ (univ : Set ℝ)
  have hA : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
  have hB : MeasurableSet B :=
    measurableSet_Icc.prod MeasurableSet.univ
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
    · simp only [indicator_of_mem (he.mpr h), indicator_of_mem h,
        smul_eq_mul]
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

theorem actual_disk_polar_integral {f : Plane → ℝ}
    (hf : Continuous f) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in Metric.closedBall (0 : Plane) R, f x) =
      ∫ r in 0..R,
        r * (∫ θ in -Real.pi..Real.pi,
          f (physicalCircle (0 : Plane) r θ)) := by
  have hp : Continuous
      (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hc : Continuous
      (fun p : ℝ × ℝ =>
        physicalCircle (0 : Plane) p.1 p.2) := by
    simpa only [physicalCircle, Function.comp_def, Prod.mk.eta] using
      (physicalComplexChart_continuous (0 : Plane)).comp hp
  let g : ℝ × ℝ → ℝ :=
    fun p => p.1 * f (physicalCircle (0 : Plane) p.1 p.2)
  have hg : Continuous g := continuous_fst.mul (hf.comp hc)
  have hcompact :
      IsCompact (Icc (0 : ℝ) R ×ˢ Icc (-Real.pi) Real.pi) :=
    isCompact_Icc.prod isCompact_Icc
  have hint :
      IntegrableOn g
        (Icc (0 : ℝ) R ×ˢ Icc (-Real.pi) Real.pi) := by
    exact ContinuousOn.integrableOn_compact hcompact hg.continuousOn
  have hintProd :
      IntegrableOn g
        (Icc (0 : ℝ) R ×ˢ Icc (-Real.pi) Real.pi)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    simpa only [← Measure.volume_eq_prod] using hint
  have hpi : -Real.pi ≤ Real.pi :=
    (neg_nonpos.mpr Real.pi_pos.le).trans Real.pi_pos.le
  calc
    (∫ x in Metric.closedBall (0 : Plane) R, f x) =
        ∫ z in Metric.closedBall (0 : ℂ) R,
          f (physicalComplexChart (0 : Plane) z) :=
      integral_physicalComplexChart f (0 : Plane) R
    _ = ∫ p in Icc (0, -Real.pi) (R, Real.pi), g p := by
      simpa only [g, physicalCircle] using
        (actual_complex_disk_rectangle
          (fun z => f (physicalComplexChart (0 : Plane) z))
          (R := R))
    _ = ∫ p in Icc (0 : ℝ) R ×ˢ Icc (-Real.pi) Real.pi, g p := by
      rw [Icc_prod_Icc]
    _ = ∫ r in Icc (0 : ℝ) R,
          ∫ θ in Icc (-Real.pi) Real.pi, g (r, θ) := by
      simpa only [← Measure.volume_eq_prod] using
        (MeasureTheory.setIntegral_prod g hintProd)
    _ = ∫ r in 0..R,
          r * (∫ θ in -Real.pi..Real.pi,
            f (physicalCircle (0 : Plane) r θ)) := by
      rw [intervalIntegral.integral_of_le hR,
        ← integral_Icc_eq_integral_Ioc]
      apply setIntegral_congr_fun measurableSet_Icc
      intro r _
      dsimp only [g]
      rw [intervalIntegral.integral_of_le hpi,
        ← integral_Icc_eq_integral_Ioc, integral_const_mul]

end RadialPower.ReversePohozaev
