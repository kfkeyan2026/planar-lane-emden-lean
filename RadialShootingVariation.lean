import RadialShootingOrdering
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

/-- Integrating an increasing positive radial flux gives the exact logarithmic lower bound. -/
theorem RegularEquation.log_lower {w dw f : ℝ → ℝ} (h : RegularEquation w dw f)
    (hf : ∀ t > 0, 0 ≤ f t) {R r : ℝ} (hR : 0 < R) (hRr : R ≤ r) :
    w R + R*dw R*Real.log (r/R) ≤ w r := by
  have hr : 0 < r := hR.trans_le hRr
  have hmass (t : ℝ) (hRt : R ≤ t) : R*dw R ≤ t*dw t := by
    rw [h.flux hR.le, h.flux (hR.le.trans hRt)]
    have hi : IntervalIntegrable (fun x => x*f x) volume 0 t :=
      (continuousOn_id.mul (h.continuous_source.mono
        (fun x (hx : x ∈ Icc 0 t) => hx.1))).intervalIntegrable_of_Icc (hR.le.trans hRt)
    exact intervalIntegral.integral_mono_interval le_rfl hR.le hRt
      (by filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
          exact mul_nonneg hx.1.le (hf x hx.1)) hi
  have hiC : IntervalIntegrable (fun t => (R*dw R)*(1/t)) volume R r :=
    (continuousOn_const.mul (continuousOn_const.div continuousOn_id
      (fun t ht => (hR.trans_le ht.1).ne'))).intervalIntegrable_of_Icc hRr
  have hiS : IntervalIntegrable dw volume R r :=
    (h.continuous_slope.mono (fun t (ht : t ∈ Icc R r) => hR.le.trans ht.1)).intervalIntegrable_of_Icc hRr
  have hint := intervalIntegral.integral_mono_on hRr hiC hiS (fun t ht => ?_)
  · rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos hR hr] at hint
    have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hRr
      (h.continuous.mono (fun t ht => hR.le.trans ht.1))
      (fun t ht => h.derivative t (hR.le.trans ht.1.le)) hiS
    rw [hid] at hint
    linarith
  · have ht0 : 0 < t := hR.trans_le ht.1
    have hh := (div_le_iff₀ ht0).mpr (by simpa only [mul_comm] using hmass t ht.1)
    simpa only [div_eq_mul_inv, one_mul] using hh

/-- An actual regular solution of the manuscript's linearized radial equations.
This definition does not identify it with a parameter derivative; that separate
identification requires differentiability of the nonlinear shooting family. -/
structure LinearizedSolution {s : ℝ} (sol : Solution s) where
  P : ℝ → ℝ
  Q : ℝ → ℝ
  dP : ℝ → ℝ
  dQ : ℝ → ℝ
  equation_P : RegularEquation P dP (fun r => Real.exp (sol.v r)*Q r)
  equation_Q : RegularEquation Q dQ (fun r => Real.exp (sol.u r)*P r)
  initial_P : P 0 = 1
  initial_Q : Q 0 = 0
  initial_dP : dP 0 = 0
  initial_dQ : dQ 0 = 0

theorem LinearizedSolution.strict {s : ℝ} {sol : Solution s} (L : LinearizedSolution sol) :
    StrictMonoOn L.P (Ici 0) ∧ StrictMonoOn L.Q (Ici 0) ∧
    ∀ r > 0, 1 < L.P r ∧ 0 < L.Q r ∧ 0 < deriv L.P r ∧ 0 < deriv L.Q r := by
  have hh := cooperative_strict L.equation_P L.equation_Q
    (by rw [L.initial_P]; norm_num) L.initial_Q
    (fun r _ hQ => mul_pos (Real.exp_pos _) hQ)
    (fun r _ hP => mul_pos (Real.exp_pos _) hP)
  refine ⟨hh.1, hh.2.1, fun r hr => ?_⟩
  have h := hh.2.2 r hr
  rw [L.initial_P, L.equation_P.slope_eq_deriv hr.le,
    L.equation_Q.slope_eq_deriv hr.le] at h
  exact h

/-- Positive logarithmic lower growth, for every positive reference radius. -/
theorem LinearizedSolution.logarithmic_growth {s : ℝ} {sol : Solution s}
    (L : LinearizedSolution sol) {R : ℝ} (hR : 0 < R) :
    0 < R*deriv L.P R ∧ 0 < R*deriv L.Q R ∧
    ∀ r ≥ R,
      L.P R + R*deriv L.P R*Real.log (r/R) ≤ L.P r ∧
      L.Q R + R*deriv L.Q R*Real.log (r/R) ≤ L.Q r := by
  have hs := L.strict
  refine ⟨mul_pos hR (hs.2.2 R hR).2.2.1, mul_pos hR (hs.2.2 R hR).2.2.2, ?_⟩
  intro r hRr
  have hP := L.equation_P.log_lower
    (fun t ht => mul_nonneg (Real.exp_pos _).le (hs.2.2 t ht).2.1.le) hR hRr
  have hQ := L.equation_Q.log_lower
    (fun t ht => mul_nonneg (Real.exp_pos _).le (by linarith [(hs.2.2 t ht).1])) hR hRr
  rw [L.equation_P.slope_eq_deriv hR.le] at hP
  rw [L.equation_Q.slope_eq_deriv hR.le] at hQ
  exact ⟨hP, hQ⟩

end RadialShooting

#print axioms RadialShooting.RegularEquation.log_lower
#print axioms RadialShooting.LinearizedSolution.strict
#print axioms RadialShooting.LinearizedSolution.logarithmic_growth
