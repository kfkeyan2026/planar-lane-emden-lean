import NecessaryLogAmplitudes
import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 3000000

open Filter
open scoped Topology

namespace RadialPower.LocalDefects

private theorem rational_log_limit
    (p q L : ℕ → ℝ) (a b : ℝ)
    (hp : Tendsto p atTop atTop)
    (hq : Tendsto q atTop atTop)
    (hL : Tendsto L atTop atTop)
    (ha : 0 < a) (hb : 0 < b)
    (hqa : Tendsto (fun n => q n / L n) atTop (nhds a))
    (hpb : Tendsto (fun n => p n / L n) atTop (nhds b)) :
    Tendsto
      (fun n =>
        (2 * (p n + 1) * L n - p n * Real.log (p n) -
          Real.log (q n)) / (p n * q n - 1))
      atTop (nhds (2 / a)) := by
  have hlog :
      Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa using
      (Real.tendsto_pow_log_div_mul_add_atTop
        (1 : ℝ) (0 : ℝ) 1 one_ne_zero)
  have hinv :
      Tendsto (fun n => 1 / L n) atTop (nhds (0 : ℝ)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ))
      atTop (nhds 1)).div_atTop hL
  have hep : ∀ᶠ n in atTop, 1 < p n :=
    hp.eventually (eventually_gt_atTop 1)
  have heq : ∀ᶠ n in atTop, 1 < q n :=
    hq.eventually (eventually_gt_atTop 1)
  have heL : ∀ᶠ n in atTop, 0 < L n :=
    hL.eventually (eventually_gt_atTop 0)
  have hlogp :
      Tendsto (fun n => Real.log (p n) / L n)
        atTop (nhds (0 : ℝ)) := by
    have ht :
        Tendsto
          (fun n => (Real.log (p n) / p n) * (p n / L n))
          atTop (nhds (0 : ℝ)) := by
      simpa using (hlog.comp hp).mul hpb
    apply ht.congr'
    filter_upwards [hep, heL] with n hpn hLn
    have hpne : p n ≠ 0 := (zero_lt_one.trans hpn).ne'
    have hLne : L n ≠ 0 := hLn.ne'
    field_simp [hpne, hLne]
  have hlogq :
      Tendsto (fun n => Real.log (q n) / L n)
        atTop (nhds (0 : ℝ)) := by
    have ht :
        Tendsto
          (fun n => (Real.log (q n) / q n) * (q n / L n))
          atTop (nhds (0 : ℝ)) := by
      simpa using (hlog.comp hq).mul hqa
    apply ht.congr'
    filter_upwards [heq, heL] with n hqn hLn
    have hqne : q n ≠ 0 := (zero_lt_one.trans hqn).ne'
    have hLne : L n ≠ 0 := hLn.ne'
    field_simp [hqne, hLne]
  have hnum :
      Tendsto
        (fun n =>
          2 * (p n / L n + 1 / L n) -
            (p n / L n) * (Real.log (p n) / L n) -
            (Real.log (q n) / L n) * (1 / L n))
        atTop (nhds (2 * b)) := by
    simpa using
      (((hpb.add hinv).const_mul 2).sub (hpb.mul hlogp)).sub
        (hlogq.mul hinv)
  have hden :
      Tendsto
        (fun n => (p n / L n) * (q n / L n) - (1 / L n) ^ 2)
        atTop (nhds (b * a)) := by
    simpa using (hpb.mul hqa).sub (hinv.pow 2)
  have hquot : (2 * b) / (b * a) = 2 / a := by
    field_simp [ha.ne', hb.ne']
  have hnormalized :
      Tendsto
        (fun n =>
          (2 * (p n / L n + 1 / L n) -
              (p n / L n) * (Real.log (p n) / L n) -
              (Real.log (q n) / L n) * (1 / L n)) /
            ((p n / L n) * (q n / L n) - (1 / L n) ^ 2))
        atTop (nhds (2 / a)) := by
    have ht := hnum.div hden (mul_ne_zero hb.ne' ha.ne')
    rw [hquot] at ht
    exact ht
  apply hnormalized.congr'
  filter_upwards [hep, heq, heL] with n hpn hqn hLn
  have hLne : L n ≠ 0 := hLn.ne'
  have hdpos : 0 < p n * q n - 1 := by
    nlinarith [mul_pos (sub_pos.mpr hpn) (sub_pos.mpr hqn)]
  have hdne : p n * q n - 1 ≠ 0 := hdpos.ne'
  have hdeneq :
      (p n / L n) * (q n / L n) - (1 / L n) ^ 2 =
        (p n * q n - 1) / (L n) ^ 2 := by
    field_simp [hLne]
  rw [hdeneq]
  field_simp [hLne, hdne]

theorem exact_log_amplitudes_limit
    (p q L A B : ℕ → ℝ) (a b : ℝ)
    (hA : ∀ n, 0 < A n)
    (hB : ∀ n, 0 < B n)
    (hp : Tendsto p atTop atTop)
    (hq : Tendsto q atTop atTop)
    (hL : Tendsto L atTop atTop)
    (ha : 0 < a)
    (hb : 0 < b)
    (hqa : Tendsto (fun n => q n / L n) atTop (nhds a))
    (hpb : Tendsto (fun n => p n / L n) atTop (nhds b))
    (hformulaA : ∀ᶠ n in atTop,
      Real.log (A n) =
        (2 * (p n + 1) * L n - p n * Real.log (p n) -
          Real.log (q n)) / (p n * q n - 1))
    (hformulaB : ∀ᶠ n in atTop,
      Real.log (B n) =
        (2 * (q n + 1) * L n - q n * Real.log (q n) -
          Real.log (p n)) / (p n * q n - 1)) :
    Tendsto A atTop (nhds (Real.exp (2 / a))) ∧
      Tendsto B atTop (nhds (Real.exp (2 / b))) := by
  have hlogA :
      Tendsto (fun n => Real.log (A n)) atTop (nhds (2 / a)) := by
    apply (rational_log_limit p q L a b hp hq hL ha hb hqa hpb).congr'
    filter_upwards [hformulaA] with n hn
    exact hn.symm
  have hlogB :
      Tendsto (fun n => Real.log (B n)) atTop (nhds (2 / b)) := by
    apply (rational_log_limit q p L b a hq hp hL hb ha hpb hqa).congr'
    filter_upwards [hformulaB] with n hn
    simpa only [mul_comm] using hn.symm
  constructor
  · have ht :=
      (Real.continuous_exp.tendsto (2 / a)).comp hlogA
    simpa only [Function.comp_def, Real.exp_log (hA _)] using ht
  · have ht :=
      (Real.continuous_exp.tendsto (2 / b)).comp hlogB
    simpa only [Function.comp_def, Real.exp_log (hB _)] using ht

end RadialPower.LocalDefects
