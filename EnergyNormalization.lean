import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Pure analysis for Proposition 5.8 (prop:least-energy-all-exponents).
No bound on p/q is assumed. The operator estimate S/(4*pi*e*sigma) -> 1
and the identification of S^(1/(1-sigma)) with PDE energy are separate
analytic obligations and are not established in this file.
-/

namespace PlanarEnergy
open Filter
open scoped Topology

noncomputable def P (p q : ℝ) := 2 * p * q / (p + q)
noncomputable def sigma (p q : ℝ) := 1 / (p + 1) + 1 / (q + 1)

theorem normalization_bounds {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 ≤ 2 - P p q * sigma p q ∧
      2 - P p q * sigma p q ≤ 2 * sigma p q := by
  have hsum : 0 < p + q := add_pos hp hq
  have hp1 : 0 < p + 1 := by linarith
  have hq1 : 0 < q + 1 := by linarith
  have hqp : 0 ≤ q / (p + q) := le_of_lt (div_pos hq hsum)
  have hpq : 0 ≤ p / (p + q) := le_of_lt (div_pos hp hsum)
  have hqp1 : q / (p + q) ≤ 1 := (div_le_one hsum).2 (by linarith)
  have hpq1 : p / (p + q) ≤ 1 := (div_le_one hsum).2 (by linarith)
  have hid : 2 - P p q * sigma p q =
      2 * ((q / (p + q)) / (p + 1) + (p / (p + q)) / (q + 1)) := by
    unfold P sigma
    field_simp
    ring
  rw [hid]
  constructor
  · positivity
  · have h1 := (div_le_div_iff_of_pos_right hp1).2 hqp1
    have h2 := (div_le_div_iff_of_pos_right hq1).2 hpq1
    unfold sigma
    linarith

theorem sigma_tendsto_zero (p q : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop) :
    Tendsto (fun n => sigma (p n) (q n)) atTop (𝓝 0) := by
  have hp1 : Tendsto (fun n => p n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) hp
  have hq1 : Tendsto (fun n => q n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) hq
  simpa [sigma, one_div] using hp1.inv_tendsto_atTop.add hq1.inv_tendsto_atTop

theorem harmonic_times_sigma_tendsto_two (p q : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop) :
    Tendsto (fun n => P (p n) (q n) * sigma (p n) (q n)) atTop (𝓝 2) := by
  have hσ := sigma_tendsto_zero p q hp hq
  have hpos : ∀ᶠ n in atTop, 0 < p n ∧ 0 < q n :=
    (hp.eventually_gt_atTop 0).and (hq.eventually_gt_atTop 0)
  have hlo : ∀ᶠ n in atTop, 0 ≤ 2 - P (p n) (q n) * sigma (p n) (q n) := by
    filter_upwards [hpos] with n hn
    exact (normalization_bounds hn.1 hn.2).1
  have hhi : ∀ᶠ n in atTop,
      2 - P (p n) (q n) * sigma (p n) (q n) ≤ 2 * sigma (p n) (q n) := by
    filter_upwards [hpos] with n hn
    exact (normalization_bounds hn.1 hn.2).2
  have herr : Tendsto (fun n => 2 - P (p n) (q n) * sigma (p n) (q n)) atTop (𝓝 0) :=
    squeeze_zero' hlo hhi (by simpa using hσ.const_mul 2)
  have h : Tendsto (fun n => 2 - (2 - P (p n) (q n) * sigma (p n) (q n)))
      atTop (𝓝 (2 - (0 : ℝ))) := tendsto_const_nhds.sub herr
  simpa only [sub_zero, sub_sub_cancel] using h

theorem arbitrary_path_energy_conversion (p q S : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hR : Tendsto (fun n => S n / (C * sigma (p n) (q n))) atTop (𝓝 1)) :
    Tendsto (fun n => P (p n) (q n) * S n ^ (1 / (1 - sigma (p n) (q n))))
      atTop (𝓝 (2 * C)) := by
  let σ : ℕ → ℝ := fun n => sigma (p n) (q n)
  let R : ℕ → ℝ := fun n => S n / (C * σ n)
  have hσ : Tendsto σ atTop (𝓝 0) := sigma_tendsto_zero p q hp hq
  have hPn := harmonic_times_sigma_tendsto_two p q hp hq
  change Tendsto R atTop (𝓝 1) at hR
  have hσpos : ∀ᶠ n in atTop, 0 < σ n := by
    filter_upwards [hp.eventually_gt_atTop 0, hq.eventually_gt_atTop 0] with n hn hm
    dsimp [σ, sigma]
    positivity
  have hRpos : ∀ᶠ n in atTop, 0 < R n := hR.eventually (eventually_gt_nhds zero_lt_one)
  have hden : Tendsto (fun n => C * R n) atTop (𝓝 C) := by
    simpa using hR.const_mul C
  have hSzero : Tendsto S atTop (𝓝 0) := by
    have ht := (hσ.const_mul C).mul hR
    simp only [mul_zero, zero_mul] at ht
    apply ht.congr'
    filter_upwards [hσpos] with n hn
    dsimp [R]
    exact mul_div_cancel₀ (S n) (ne_of_gt (mul_pos hC hn))
  have hSpos : ∀ᶠ n in atTop, 0 < S n := by
    filter_upwards [hσpos, hRpos] with n hn hr
    have hid : C * σ n * R n = S n := by
      dsimp [R]
      exact mul_div_cancel₀ (S n) (ne_of_gt (mul_pos hC hn))
    rw [← hid]
    exact mul_pos (mul_pos hC hn) hr
  have hSlog : Tendsto (fun n => S n * Real.log (S n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_mul_log.tendsto 0).comp hSzero
  have hσlog : Tendsto (fun n => σ n * Real.log (S n)) atTop (𝓝 0) := by
    have ht := hSlog.div hden (ne_of_gt hC)
    simp only [zero_div] at ht
    apply ht.congr'
    filter_upwards [hσpos, hRpos] with n hn hr
    apply (div_eq_iff (ne_of_gt (mul_pos hC hr))).2
    dsimp [R]
    field_simp
  have hden1 : Tendsto (fun n => 1 - σ n) atTop (𝓝 1) := by
    simpa using hσ.const_sub 1
  have hcorr : Tendsto (fun n => σ n * Real.log (S n) / (1 - σ n)) atTop (𝓝 0) := by
    convert hσlog.div hden1 one_ne_zero using 1
    · funext n
      rfl
    · simp
  have hexp : Tendsto (fun n => Real.exp (σ n * Real.log (S n) / (1 - σ n)))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hcorr
  have hbase : Tendsto (fun n => (P (p n) (q n) * σ n) * C * R n)
      atTop (𝓝 (2 * C)) := by
    simpa using (hPn.mul_const C).mul hR
  have hfull := hbase.mul hexp
  simp only [mul_one] at hfull
  apply hfull.congr'
  filter_upwards [hσpos, hSpos, hden1.eventually_ne one_ne_zero] with n hsn hSp h1
  change (P (p n) (q n) * σ n * C * R n) *
      Real.exp (σ n * Real.log (S n) / (1 - σ n)) =
      P (p n) (q n) * S n ^ (1 / (1 - σ n))
  have hid : P (p n) (q n) * σ n * C * R n = P (p n) (q n) * S n := by
    dsimp [R]
    field_simp
  rw [hid, Real.rpow_def_of_pos hSp]
  have he : Real.log (S n) * (1 / (1 - σ n)) =
      Real.log (S n) + σ n * Real.log (S n) / (1 - σ n) := by
    field_simp
    ring
  rw [he, Real.exp_add, Real.exp_log hSp]
  ring

theorem least_energy_normalization_limit (p q S : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hR : Tendsto (fun n => S n / ((4 * Real.pi * Real.exp 1) * sigma (p n) (q n)))
      atTop (𝓝 1)) :
    Tendsto (fun n => P (p n) (q n) * S n ^ (1 / (1 - sigma (p n) (q n))))
      atTop (𝓝 (8 * Real.pi * Real.exp 1)) := by
  have h := arbitrary_path_energy_conversion p q S (4 * Real.pi * Real.exp 1)
    (by positivity) hp hq hR
  have hc : 2 * (4 * Real.pi * Real.exp 1) = 8 * Real.pi * Real.exp 1 := by ring
  rw [hc] at h
  exact h

end PlanarEnergy

#print axioms PlanarEnergy.normalization_bounds
#print axioms PlanarEnergy.sigma_tendsto_zero
#print axioms PlanarEnergy.harmonic_times_sigma_tendsto_two
#print axioms PlanarEnergy.arbitrary_path_energy_conversion
#print axioms PlanarEnergy.least_energy_normalization_limit
