import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.PolarDivergence
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set MeasureTheory Real
open scoped Topology ContDiff Interval

namespace RadialPower.ReducedEquations

private theorem integral_closedBall_eq_polar (f : ℂ → ℝ) {R : ℝ} :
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

private theorem planeDivergence_complex {F G : ℂ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (Complex.equivRealProdCLM.symm p))
    (hG : DifferentiableAt ℝ G (Complex.equivRealProdCLM.symm p)) :
    DifferentialGeometry.Analysis.planeDivergence
      (F ∘ Complex.equivRealProdCLM.symm)
      (G ∘ Complex.equivRealProdCLM.symm) p =
      DifferentialGeometry.Analysis.complexDivergence F G
        (Complex.equivRealProdCLM.symm p) := by
  unfold DifferentialGeometry.Analysis.planeDivergence
    DifferentialGeometry.Analysis.complexDivergence
  rw [fderiv_comp p hF Complex.equivRealProdCLM.symm.differentiableAt,
    fderiv_comp p hG Complex.equivRealProdCLM.symm.differentiableAt]
  rw [Complex.equivRealProdCLM.symm.hasFDerivAt.fderiv]
  simp [Complex.equivRealProdCLM_symm_apply]

private theorem polar_eq_circleMap (ρ θ : ℝ) :
    Complex.polarCoord.symm (ρ, θ) = circleMap 0 ρ θ := by
  simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]

theorem integral_complexDivergence_closedBall {F G : ℂ → ℝ} {R : ℝ}
    (hR : 0 < R)
    (hF : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ContDiffAt ℝ 1 F z)
    (hG : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ContDiffAt ℝ 1 G z) :
    (∫ z in Metric.closedBall (0 : ℂ) R,
      DifferentialGeometry.Analysis.complexDivergence F G z) =
      ∫ θ in -Real.pi..Real.pi, R *
        (F (circleMap 0 R θ) * Real.cos θ +
          G (circleMap 0 R θ) * Real.sin θ) := by
  have hmem (p : ℝ × ℝ)
      (hp : p ∈ Icc (0, -Real.pi) (R, Real.pi)) :
      Complex.polarCoord.symm p ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right,
      Complex.norm_polarCoord_symm, abs_of_nonneg hp.1.1]
    exact hp.2.1
  have hcF (p : ℝ × ℝ)
      (hp : p ∈ Icc (0, -Real.pi) (R, Real.pi)) :
      ContDiffAt ℝ 1 (F ∘ Complex.equivRealProdCLM.symm)
        (polarCoord.symm p) :=
    (hF _ (hmem p hp)).comp (polarCoord.symm p)
      Complex.equivRealProdCLM.symm.contDiff.contDiffAt
  have hcG (p : ℝ × ℝ)
      (hp : p ∈ Icc (0, -Real.pi) (R, Real.pi)) :
      ContDiffAt ℝ 1 (G ∘ Complex.equivRealProdCLM.symm)
        (polarCoord.symm p) :=
    (hG _ (hmem p hp)).comp (polarCoord.symm p)
      Complex.equivRealProdCLM.symm.contDiff.contDiffAt
  rw [integral_closedBall_eq_polar]
  have h := DifferentialGeometry.Analysis.integral_polar_divergence
    hR.le hcF hcG
  calc
    (∫ p in Icc (0, -Real.pi) (R, Real.pi),
        p.1 * DifferentialGeometry.Analysis.complexDivergence F G
          (Complex.polarCoord.symm p)) =
        ∫ p in Icc (0, -Real.pi) (R, Real.pi),
          p.1 * DifferentialGeometry.Analysis.planeDivergence
            (F ∘ Complex.equivRealProdCLM.symm)
            (G ∘ Complex.equivRealProdCLM.symm) (polarCoord.symm p) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro p hp
      dsimp only
      congr 1
      exact (planeDivergence_complex (p := polarCoord.symm p)
        ((hF _ (hmem p hp)).differentiableAt (by norm_num))
        ((hG _ (hmem p hp)).differentiableAt (by norm_num))).symm
    _ = ∫ θ in -Real.pi..Real.pi, R *
        (F (circleMap 0 R θ) * Real.cos θ +
          G (circleMap 0 R θ) * Real.sin θ) := by
      simp only [DifferentialGeometry.Analysis.polarRadialFlux,
        Function.comp_apply, zero_mul, intervalIntegral.integral_zero,
        sub_zero] at h
      change
        (∫ p in Icc (0, -Real.pi) (R, Real.pi),
          p.1 * DifferentialGeometry.Analysis.planeDivergence
            (F ∘ Complex.equivRealProdCLM.symm)
            (G ∘ Complex.equivRealProdCLM.symm) (polarCoord.symm p)) =
          ∫ θ in -Real.pi..Real.pi, R *
            (F (Complex.polarCoord.symm (R, θ)) * Real.cos θ +
              G (Complex.polarCoord.symm (R, θ)) * Real.sin θ) at h
      simpa only [polar_eq_circleMap] using h

end RadialPower.ReducedEquations
