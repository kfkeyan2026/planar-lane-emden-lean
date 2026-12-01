import ReversePohozaevCircularMean
import Mathlib.Analysis.Convex.Integral

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology

namespace RadialPower.ReversePohozaev

open RadialPower.ReducedEquations RadialPower.ProjectedLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem interval_exp_mean_le
    {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hab : a < b) :
    Real.exp ((∫ t in a..b, f t) / (b - a)) ≤
      (∫ t in a..b, Real.exp (f t)) / (b - a) := by
  have hd : 0 < b - a := sub_pos.mpr hab
  have hfi : IntervalIntegrable f volume a b :=
    (show ContinuousOn f (uIcc a b) by
      simpa only [uIcc_of_le hab.le] using hf).intervalIntegrable
  have hei : IntervalIntegrable (fun t => Real.exp (f t)) volume a b :=
    (show ContinuousOn (fun t => Real.exp (f t)) (uIcc a b) by
      simpa only [uIcc_of_le hab.le, Function.comp_def] using
        Real.continuous_exp.comp_continuousOn hf).intervalIntegrable
  let m : ℝ := (∫ t in a..b, f t) / (b - a)
  have hm : m * (b - a) = ∫ t in a..b, f t :=
    ((div_eq_iff (ne_of_gt hd)).mp
      (show (∫ t in a..b, f t) / (b - a) = m from rfl)).symm
  have hli : IntervalIntegrable (fun t => 1 + f t - m) volume a b :=
    (intervalIntegrable_const.add hfi).sub intervalIntegrable_const
  have ht (t : ℝ) :
      Real.exp m * (1 + f t - m) ≤ Real.exp (f t) := by
    have h := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (f t - m)) (Real.exp_pos m).le
    calc
      Real.exp m * (1 + f t - m) =
          Real.exp m * ((f t - m) + 1) := by ring
      _ ≤ Real.exp m * Real.exp (f t - m) := h
      _ = Real.exp (f t) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hbound := intervalIntegral.integral_mono_on hab.le
    (hli.const_mul (Real.exp m)) hei (fun t _ => ht t)
  have hvalue :
      (∫ t in a..b, Real.exp m * (1 + f t - m)) =
        Real.exp m * (b - a) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        (intervalIntegrable_const.add hfi) intervalIntegrable_const,
      intervalIntegral.integral_add intervalIntegrable_const hfi]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    congr 1
    nlinarith [hm]
  rw [hvalue] at hbound
  exact (le_div_iff₀ hd).mpr hbound

theorem circularMean_exp_le
    {u : Plane → ℝ} (hu : Continuous u) (R : ℝ) :
    Real.exp (circularMean u R) ≤
      (∫ θ in -Real.pi..Real.pi,
        Real.exp (u (physicalCircle (0 : Plane) R θ))) /
        (2 * Real.pi) := by
  have hn : Continuous (fun θ : ℝ => circleNormal θ) := by
    have hexpansion (θ : ℝ) :
        circleNormal θ =
          Real.cos θ • (EuclideanSpace.single 0 1 : Plane) +
            Real.sin θ • (EuclideanSpace.single 1 1 : Plane) := by
      ext i
      fin_cases i <;>
        simp [circleNormal_zero, circleNormal_one, EuclideanSpace.single,
          PiLp.add_apply, PiLp.smul_apply]
    have hcontinuous : Continuous (fun θ : ℝ =>
        Real.cos θ • (EuclideanSpace.single 0 1 : Plane) +
          Real.sin θ • (EuclideanSpace.single 1 1 : Plane)) := by
      convert
        (Real.continuous_cos.smul
          (continuous_const : Continuous
            (fun _ : ℝ => (EuclideanSpace.single 0 1 : Plane)))).add
          (Real.continuous_sin.smul
            (continuous_const : Continuous
              (fun _ : ℝ => (EuclideanSpace.single 1 1 : Plane)))) using 1
      funext z
      rfl
    simpa only [← hexpansion] using hcontinuous
  have hc : Continuous (fun θ : ℝ => physicalCircle (0 : Plane) R θ) := by
    have hcontinuous : Continuous (fun θ : ℝ => R • circleNormal θ) := by
      convert
        (continuous_const : Continuous (fun _ : ℝ => R)).smul hn using 1
      funext z
      rfl
    simpa only [physicalCircle_eq_circle, zero_add] using hcontinuous
  have h := interval_exp_mean_le (hu.comp hc).continuousOn
    (show -Real.pi < Real.pi by linarith [Real.pi_pos])
  simpa only [circularMean, sub_neg_eq_add, ← two_mul, Function.comp_def] using h

end RadialPower.ReversePohozaev
