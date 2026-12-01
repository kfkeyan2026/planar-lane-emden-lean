import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 6000000

noncomputable section
open Set

namespace RadialPower.ProjectedLinear

private theorem four_term_bound {a b c d x y z w : ℝ}
    (ha : |a| ≤ x) (hb : |b| ≤ y) (hc : |c| ≤ z) (hd : |d| ≤ w) :
    |a + b - c - d| ≤ x + y + z + w := by
  calc
    |a + b - c - d| ≤ |a + b - c| + |d| := abs_sub _ _
    _ ≤ (|a + b| + |c|) + |d| := by
      gcongr
      exact abs_sub _ _
    _ ≤ (|a| + |b| + |c|) + |d| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ x + y + z + w := by linarith

theorem explicit_amplitude_log_errors_uniform {k0 k1 E : ℝ}
    (hk0 : 0 < k0) (hk : k0 ≤ k1) (hE : 0 ≤ E) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p k ell : ℝ,
      P ≤ p → k ∈ Icc k0 k1 → |ell| ≤ E →
      2 ≤ p ∧ 2 ≤ k*p ∧
      |(2*(p+1)*(p*(k/(2*(1+k)))+ell)-p*Real.log p-Real.log (k*p))/(p*(k*p)-1)
          -1/(1+k)| ≤ C*(1+Real.log p)/p ∧
      |(2*(k*p+1)*(p*(k/(2*(1+k)))+ell)-(k*p)*Real.log (k*p)-Real.log p)/(p*(k*p)-1)
          -k/(1+k)| ≤ C*(1+Real.log p)/p := by
  let H : ℝ := |Real.log k0| + |Real.log k1|
  let M : ℝ := k1 + 2
  let B : ℝ := M * (2 + 2 * E + H)
  have hk1 : 0 < k1 := lt_of_lt_of_le hk0 hk
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hM : 2 ≤ M := by dsimp [M]; linarith
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨max 2 (2 / k0), 2 * B / k0, ?_, by positivity, ?_⟩
  · exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
  intro p k ell hp hkmem hell
  have hp2 : 2 ≤ p := le_trans (le_max_left _ _) hp
  have hpdiv : 2 / k0 ≤ p := le_trans (le_max_right _ _) hp
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hkpos : 0 < k := lt_of_lt_of_le hk0 hkmem.1
  have hkden : 0 < 1 + k := by linarith
  have hk0p : 2 ≤ k0 * p := by
    have := (div_le_iff₀ hk0).mp hpdiv
    nlinarith
  have hkp : 2 ≤ k * p := by
    have := mul_le_mul_of_nonneg_right hkmem.1 hp0.le
    nlinarith
  have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hlogk : |Real.log k| ≤ H := by
    have hlo := Real.log_le_log hk0 hkmem.1
    have hhi := Real.log_le_log hkpos hkmem.2
    apply abs_le.mpr
    constructor
    · dsimp [H]
      have := neg_abs_le (Real.log k0)
      have := abs_nonneg (Real.log k1)
      linarith
    · dsimp [H]
      have := le_abs_self (Real.log k1)
      have := abs_nonneg (Real.log k0)
      linarith
  have hmulLog : Real.log (k * p) = Real.log k + Real.log p :=
    Real.log_mul hkpos.ne' hp0.ne'
  have hpp : p + 1 ≤ M * p := by
    have := mul_le_mul_of_nonneg_right hM hp0.le
    nlinarith
  have hkpp : k * p + 1 ≤ M * p := by
    have := mul_le_mul_of_nonneg_right hkmem.2 hp0.le
    dsimp [M]
    nlinarith
  have hmp : 1 ≤ M * p := by
    have := mul_le_mul_of_nonneg_right hM hp0.le
    nlinarith
  have hkpmp : k * p ≤ M * p := by linarith
  have hfrac1 : |(k * p + 1) / (1 + k)| ≤ M * p := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (k * p + 1) / (1 + k))]
    apply le_trans (show (k * p + 1) / (1 + k) ≤ p + 1 from ?_) hpp
    apply (div_le_iff₀ hkden).mpr
    nlinarith
  have hfrac2 : |k * (p + 1) / (1 + k)| ≤ M * p := by
    rw [abs_of_nonneg (by positivity : 0 ≤ k * (p + 1) / (1 + k))]
    apply le_trans (show k * (p + 1) / (1 + k) ≤ p + 1 from ?_) hpp
    apply (div_le_iff₀ hkden).mpr
    nlinarith
  have hell1 : |2 * (p + 1) * ell| ≤ 2 * M * p * E := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (p + 1))]
    calc
      2 * (p + 1) * |ell| ≤ 2 * (p + 1) * E :=
        mul_le_mul_of_nonneg_left hell (by positivity)
      _ ≤ 2 * M * p * E := by nlinarith [mul_le_mul_of_nonneg_right hpp hE]
  have hell2 : |2 * (k * p + 1) * ell| ≤ 2 * M * p * E := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (k * p + 1))]
    calc
      2 * (k * p + 1) * |ell| ≤ 2 * (k * p + 1) * E :=
        mul_le_mul_of_nonneg_left hell (by positivity)
      _ ≤ 2 * M * p * E := by nlinarith [mul_le_mul_of_nonneg_right hkpp hE]
  have hplog : |(p + 1) * Real.log p| ≤ M * p * Real.log p := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (p + 1) * Real.log p)]
    exact mul_le_mul_of_nonneg_right hpp hlog
  have hkplog : |(k * p + 1) * Real.log p| ≤ M * p * Real.log p := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (k * p + 1) * Real.log p)]
    exact mul_le_mul_of_nonneg_right hkpp hlog
  have hklog1 : |Real.log k| ≤ M * p * H := by
    exact le_trans hlogk (by nlinarith [mul_le_mul_of_nonneg_right hmp hH])
  have hklog2 : |(k * p) * Real.log k| ≤ M * p * H := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ k * p)]
    calc
      k * p * |Real.log k| ≤ k * p * H :=
        mul_le_mul_of_nonneg_left hlogk (by positivity)
      _ ≤ M * p * H := mul_le_mul_of_nonneg_right hkpmp hH
  have hsum :
      M * p + 2 * M * p * E + M * p * Real.log p + M * p * H
        ≤ B * p * (1 + Real.log p) := by
    dsimp [B]
    have hx : 0 ≤ M * p * (1 + 2 * E + H) * Real.log p := by positivity
    nlinarith
  have hn1 :
      |(k * p + 1) / (1 + k) + 2 * (p + 1) * ell
        - (p + 1) * Real.log p - Real.log k|
        ≤ B * p * (1 + Real.log p) :=
    le_trans (four_term_bound hfrac1 hell1 hplog hklog1) hsum
  have hn2 :
      |k * (p + 1) / (1 + k) + 2 * (k * p + 1) * ell
        - (k * p + 1) * Real.log p - (k * p) * Real.log k|
        ≤ B * p * (1 + Real.log p) :=
    le_trans (four_term_bound hfrac2 hell2 hkplog hklog2) hsum
  have hDlow : (k0 / 2) * p ^ 2 ≤ p * (k * p) - 1 := by
    have ha := mul_le_mul_of_nonneg_right hkmem.1 (sq_nonneg p)
    have hb := mul_le_mul_of_nonneg_right hk0p hp0.le
    nlinarith
  have hbase : 0 < (k0 / 2) * p ^ 2 := by positivity
  have hD : 0 < p * (k * p) - 1 := lt_of_lt_of_le hbase hDlow
  have hquot :
      B * p * (1 + Real.log p) / (p * (k * p) - 1)
        ≤ (2 * B / k0) * (1 + Real.log p) / p := by
    calc
      B * p * (1 + Real.log p) / (p * (k * p) - 1)
          ≤ B * p * (1 + Real.log p) / ((k0 / 2) * p ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hbase hDlow
      _ = (2 * B / k0) * (1 + Real.log p) / p := by
        field_simp
  refine ⟨hp2, hkp, ?_, ?_⟩
  · have hid :
        (2 * (p + 1) * (p * (k / (2 * (1 + k))) + ell)
          - p * Real.log p - Real.log (k * p)) / (p * (k * p) - 1)
          - 1 / (1 + k)
        = ((k * p + 1) / (1 + k) + 2 * (p + 1) * ell
          - (p + 1) * Real.log p - Real.log k) / (p * (k * p) - 1) := by
      rw [hmulLog]
      apply (eq_div_iff hD.ne').mpr
      rw [sub_mul, div_mul_cancel₀ _ hD.ne']
      field_simp
      ring
    rw [hid, abs_div, abs_of_pos hD]
    exact le_trans (div_le_div_of_nonneg_right hn1 hD.le) hquot
  · have hid :
        (2 * (k * p + 1) * (p * (k / (2 * (1 + k))) + ell)
          - (k * p) * Real.log (k * p) - Real.log p) / (p * (k * p) - 1)
          - k / (1 + k)
        = (k * (p + 1) / (1 + k) + 2 * (k * p + 1) * ell
          - (k * p + 1) * Real.log p - (k * p) * Real.log k)
            / (p * (k * p) - 1) := by
      rw [hmulLog]
      apply (eq_div_iff hD.ne').mpr
      rw [sub_mul, div_mul_cancel₀ _ hD.ne']
      field_simp
      ring
    rw [hid, abs_div, abs_of_pos hD]
    exact le_trans (div_le_div_of_nonneg_right hn2 hD.le) hquot

end RadialPower.ProjectedLinear
