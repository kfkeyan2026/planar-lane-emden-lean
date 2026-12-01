import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

open Set MeasureTheory
open scoped Topology

namespace RadialPower.LinearInverse

noncomputable section

theorem periodic_second_derivative_integral {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hf0 : f b = f a) (hf1 : deriv f b = deriv f a)
    (hg0 : g b = g a) (hg1 : deriv g b = deriv g a) :
    (∫ t in a..b, deriv (deriv f) t * g t) =
      ∫ t in a..b, f t * deriv (deriv g) t := by
  have hfd : ContDiff ℝ 1 (deriv f) :=
    (hf.of_le (by norm_num) : ContDiff ℝ (1 + 1) f).deriv'
  have hgd : ContDiff ℝ 1 (deriv g) :=
    (hg.of_le (by norm_num) : ContDiff ℝ (1 + 1) g).deriv'
  have hfdd : ContDiff ℝ 0 (deriv (deriv f)) :=
    (hfd.of_le (by norm_num) : ContDiff ℝ (0 + 1) (deriv f)).deriv'
  have hgdd : ContDiff ℝ 0 (deriv (deriv g)) :=
    (hgd.of_le (by norm_num) : ContDiff ℝ (0 + 1) (deriv g)).deriv'
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdg : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hddf : Differentiable ℝ (deriv f) :=
    hfd.differentiable (by norm_num)
  have hddg : Differentiable ℝ (deriv g) :=
    hgd.differentiable (by norm_num)
  have hif : IntervalIntegrable (deriv f) volume a b :=
    hfd.continuous.intervalIntegrable a b
  have hig : IntervalIntegrable (deriv g) volume a b :=
    hgd.continuous.intervalIntegrable a b
  have hiff : IntervalIntegrable (deriv (deriv f)) volume a b :=
    hfdd.continuous.intervalIntegrable a b
  have higg : IntervalIntegrable (deriv (deriv g)) volume a b :=
    hgdd.continuous.intervalIntegrable a b
  have hfirst :
      (∫ t in a..b, deriv (deriv f) t * g t) =
        -(∫ t in a..b, deriv f t * deriv g t) := by
    have hparts :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := g) (v := deriv f)
        (u' := deriv g) (v' := deriv (deriv f))
        (fun t _ => (hdg t).hasDerivAt)
        (fun t _ => (hddf t).hasDerivAt)
        hig hiff
    simpa only [hf1, hg0, sub_self, zero_sub, mul_comm] using hparts
  have hsecond :
      (∫ t in a..b, f t * deriv (deriv g) t) =
        -(∫ t in a..b, deriv f t * deriv g t) := by
    have hparts :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := f) (v := deriv g)
        (u' := deriv f) (v' := deriv (deriv g))
        (fun t _ => (hdf t).hasDerivAt)
        (fun t _ => (hddg t).hasDerivAt)
        hif higg
    simpa only [hf0, hg1, sub_self, zero_sub] using hparts
  exact hfirst.trans hsecond.symm

theorem periodic_eigenfunction_projection {f g : ℝ → ℝ} {a b lam : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hf0 : f b = f a) (hf1 : deriv f b = deriv f a)
    (hg0 : g b = g a) (hg1 : deriv g b = deriv g a)
    (hODE : ∀ t, deriv (deriv g) t = -lam * g t) :
    (∫ t in a..b, deriv (deriv f) t * g t) =
      -lam * ∫ t in a..b, f t * g t := by
  rw [periodic_second_derivative_integral hf hg hf0 hf1 hg0 hg1]
  simp_rw [hODE]
  calc
    (∫ t in a..b, f t * (-lam * g t)) =
        ∫ t in a..b, (-lam) * (f t * g t) := by
      apply intervalIntegral.integral_congr
      intro t _
      ring
    _ = -lam * ∫ t in a..b, f t * g t := by
      rw [intervalIntegral.integral_const_mul]

end

end RadialPower.LinearInverse
