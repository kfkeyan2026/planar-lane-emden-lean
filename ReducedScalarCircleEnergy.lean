import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option warningAsError true

noncomputable section
open Set Filter
open scoped Topology

namespace RadialPower.ReducedEquations

theorem scalar_circle_energy_uniform_decay {k0 D : ℝ} (hk : 0 < k0) (hD : 0 < D) :
  ∃ P : ℝ, 0 < P ∧ ∀ p κ u v : ℝ, P ≤ p → k0 ≤ κ →
    |u| ≤ D/p → |v| ≤ D/p →
    p^2 * |(max v 0)^(p+1)/(p+1) + (max u 0)^(κ*p+1)/(κ*p+1)| ≤ 1/p := by
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloghalf : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  have hpower :
      ∀ x t a : ℝ, 0 ≤ x → x ≤ (1 : ℝ) / 2 → 0 ≤ t → a ≤ t →
        x ^ t ≤ Real.exp (-Real.log 2 * a) := by
    intro x t a hx hxh ht hat
    calc
      x ^ t ≤ ((1 : ℝ) / 2) ^ t := Real.rpow_le_rpow hx hxh ht
      _ = Real.exp (-Real.log 2 * t) := by
        rw [Real.rpow_def_of_pos (by norm_num), hloghalf]
      _ ≤ Real.exp (-Real.log 2 * a) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonpos_left hat (neg_nonpos.mpr hlogpos.le)
  have he (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) := by
    norm_cast
  have hlim₁ :
      Tendsto (fun p : ℝ => p ^ 3 * Real.exp (-Real.log 2 * p))
        atTop (𝓝 0) := by
    have hh :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (Real.log 2) hlogpos
    simp_rw [he] at hh
    exact hh
  have hlim₂ :
      Tendsto (fun p : ℝ => p ^ 3 * Real.exp (-(Real.log 2 * k0) * p))
        atTop (𝓝 0) := by
    have hh :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
        3 (Real.log 2 * k0) (mul_pos hlogpos hk)
    simp_rw [he] at hh
    exact hh
  have hlim :
      Tendsto
        (fun p : ℝ =>
          p ^ 3 * (Real.exp (-Real.log 2 * p) +
            Real.exp (-(Real.log 2 * k0) * p)))
        atTop (𝓝 0) := by
    simpa only [← mul_add, add_zero] using hlim₁.add hlim₂
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  refine ⟨max 1 (max (2 * D) T), ?_, ?_⟩
  · exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  intro p κ u v hP hκ hu hv
  have hp1 : 1 ≤ p := (le_max_left _ _).trans hP
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hpD : 2 * D ≤ p :=
    (le_max_left (2 * D) T).trans ((le_max_right _ _).trans hP)
  have hpT : T ≤ p :=
    (le_max_right (2 * D) T).trans ((le_max_right _ _).trans hP)
  have hκpos : 0 < κ := hk.trans_le hκ
  have hκp : 0 ≤ κ * p := (mul_pos hκpos hp).le
  have hDp : D / p ≤ (1 : ℝ) / 2 := by
    apply (div_le_iff₀ hp).2
    linarith
  have huhalf : max u 0 ≤ (1 : ℝ) / 2 := by
    apply max_le
    · exact (le_abs_self u).trans (hu.trans hDp)
    · norm_num
  have hvhalf : max v 0 ≤ (1 : ℝ) / 2 := by
    apply max_le
    · exact (le_abs_self v).trans (hv.trans hDp)
    · norm_num
  have hvpow :
      (max v 0) ^ (p + 1) ≤ Real.exp (-Real.log 2 * p) :=
    hpower (max v 0) (p + 1) p (le_max_right _ _) hvhalf
      (by linarith) (by linarith)
  have hupow :
      (max u 0) ^ (κ * p + 1) ≤ Real.exp (-(Real.log 2 * k0) * p) := by
    have ha : k0 * p ≤ κ * p + 1 := by
      have := mul_le_mul_of_nonneg_right hκ hp.le
      linarith
    have hh := hpower (max u 0) (κ * p + 1) (k0 * p)
      (le_max_right _ _) huhalf (by linarith) ha
    simpa only [neg_mul, mul_assoc] using hh
  have hvden : 0 < p + 1 := by linarith
  have huden : 0 < κ * p + 1 := by linarith
  have hvterm :
      (max v 0) ^ (p + 1) / (p + 1) ≤ Real.exp (-Real.log 2 * p) := by
    apply (div_le_iff₀ hvden).2
    have hh : 0 ≤ Real.exp (-Real.log 2 * p) * p :=
      mul_nonneg (Real.exp_pos _).le hp.le
    nlinarith
  have huterm :
      (max u 0) ^ (κ * p + 1) / (κ * p + 1) ≤
        Real.exp (-(Real.log 2 * k0) * p) := by
    apply (div_le_iff₀ huden).2
    have hh : 0 ≤ Real.exp (-(Real.log 2 * k0) * p) * (κ * p) :=
      mul_nonneg (Real.exp_pos _).le hκp
    nlinarith
  have hsumpos :
      0 ≤ (max v 0) ^ (p + 1) / (p + 1) +
        (max u 0) ^ (κ * p + 1) / (κ * p + 1) :=
    add_nonneg
      (div_nonneg (Real.rpow_nonneg (le_max_right _ _) _) hvden.le)
      (div_nonneg (Real.rpow_nonneg (le_max_right _ _) _) huden.le)
  have hsum :
      |(max v 0) ^ (p + 1) / (p + 1) +
        (max u 0) ^ (κ * p + 1) / (κ * p + 1)| ≤
        Real.exp (-Real.log 2 * p) +
          Real.exp (-(Real.log 2 * k0) * p) := by
    rw [abs_of_nonneg hsumpos]
    exact add_le_add hvterm huterm
  have hdecay :
      p ^ 3 * (Real.exp (-Real.log 2 * p) +
        Real.exp (-(Real.log 2 * k0) * p)) ≤ 1 :=
    (hT p hpT).le
  calc
    p ^ 2 * |(max v 0) ^ (p + 1) / (p + 1) +
        (max u 0) ^ (κ * p + 1) / (κ * p + 1)| ≤
        p ^ 2 * (Real.exp (-Real.log 2 * p) +
          Real.exp (-(Real.log 2 * k0) * p)) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg p)
    _ ≤ 1 / p := by
      apply (le_div_iff₀ hp).2
      nlinarith [hdecay]

end RadialPower.ReducedEquations
