import NonlinearExteriorSecond

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open Set

namespace RadialPower.Residual

private theorem power_two_jet_domination {q x : ℝ}
    (hq : 2 < q) (hx : max x 0 ≤ 1) :
    |(max x 0)^q| ≤
        |deriv (deriv (fun t : ℝ => (max t 0)^q)) x| ∧
      |deriv (fun t : ℝ => (max t 0)^q) x| ≤
        |deriv (deriv (fun t : ℝ => (max t 0)^q)) x| := by
  have hb : 0 ≤ max x 0 := le_max_right _ _
  have hq0 : 0 ≤ q := by linarith
  have hqm1 : 0 ≤ q - 1 := by linarith
  have hr0 : 0 ≤ (max x 0)^(q - 2) := Real.rpow_nonneg hb _
  have hv : (max x 0)^q ≤ (max x 0)^(q - 2) :=
    Real.rpow_le_rpow_of_exponent_ge' hb hx
      (by linarith : 0 ≤ q - 2) (by linarith : q - 2 ≤ q)
  have hd : (max x 0)^(q - 1) ≤ (max x 0)^(q - 2) :=
    Real.rpow_le_rpow_of_exponent_ge' hb hx
      (by linarith : 0 ≤ q - 2) (by linarith : q - 2 ≤ q - 1)
  have hc1 : 1 ≤ q * (q - 1) := by nlinarith
  have hcq : q ≤ q * (q - 1) := by nlinarith
  rw [deriv_positive_part_power (by linarith : 1 < q),
    second_deriv_positive_part_power hq]
  rw [abs_of_nonneg (Real.rpow_nonneg hb q),
    abs_of_nonneg (mul_nonneg hq0 (Real.rpow_nonneg hb (q - 1))),
    abs_of_nonneg (mul_nonneg (mul_nonneg hq0 hqm1) hr0)]
  constructor
  · calc
      (max x 0)^q ≤ (max x 0)^(q - 2) := hv
      _ = 1 * (max x 0)^(q - 2) := by ring
      _ ≤ q * (q - 1) * (max x 0)^(q - 2) :=
        mul_le_mul_of_nonneg_right hc1 hr0
  · calc
      q * (max x 0)^(q - 1) ≤ q * (max x 0)^(q - 2) :=
        mul_le_mul_of_nonneg_left hd hq0
      _ ≤ q * (q - 1) * (max x 0)^(q - 2) :=
        mul_le_mul_of_nonneg_right hcq hr0

theorem uniform_small_power_two_jets {C C₀ k₀ k₁ M : ℝ}
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hk₀ : 0 < k₀) (hM : 0 ≤ M) :
    ∃ P : ℝ, 0 < P ∧ ∀ p κ : ℝ, P ≤ p → κ ∈ Set.Icc k₀ k₁ →
      2 < p ∧ 2 < κ*p ∧ ∀ U V hU hV : ℝ,
      |U|+|V| ≤ C/p → |hU| ≤ C₀/p → |hV| ≤ C₀/p →
      |(max (V+hV) 0)^p|+|(max (U+hU) 0)^(κ*p)|+
      |deriv (fun t : ℝ => (max t 0)^p) (V+hV)|+
      |deriv (fun t : ℝ => (max t 0)^(κ*p)) (U+hU)|+
      |deriv (deriv (fun t : ℝ => (max t 0)^p)) (V+hV)|+
      |deriv (deriv (fun t : ℝ => (max t 0)^(κ*p))) (U+hU)|
        ≤ Real.exp (-M*p) := by
  obtain ⟨P, hP, hs⟩ :=
    uniform_small_second_derivatives hC hC₀ hk₀
      (show 0 ≤ M + 1 by linarith)
  refine ⟨max P (max 3 (C + C₀ + 1)),
    hP.trans_le (le_max_left _ _), ?_⟩
  intro p κ hp hκ
  have hpP : P ≤ p := (le_max_left _ _).trans hp
  have hpExtra : max 3 (C + C₀ + 1) ≤ p :=
    (le_max_right _ _).trans hp
  have hp3 : 3 ≤ p := (le_max_left _ _).trans hpExtra
  have hpC : C + C₀ + 1 ≤ p := (le_max_right _ _).trans hpExtra
  have hp0 : 0 < p := by linarith
  obtain ⟨hpp, hqp, hsecond⟩ := hs p κ hpP hκ
  refine ⟨hpp, hqp, ?_⟩
  intro U V hU hV hUV hhU hhV
  have hratio : (C + C₀) / p ≤ 1 := by
    apply (div_le_iff₀ hp0).2
    linarith
  have hxV : max (V + hV) 0 ≤ 1 := by
    apply le_trans (max_le ?_ ?_) hratio
    · calc
        V + hV ≤ |V| + |hV| :=
          (le_abs_self _).trans (abs_add_le _ _)
        _ ≤ C / p + C₀ / p :=
          add_le_add
            ((le_add_of_nonneg_left (abs_nonneg U)).trans hUV) hhV
        _ = (C + C₀) / p := by ring
    · exact div_nonneg (add_nonneg hC hC₀) hp0.le
  have hxU : max (U + hU) 0 ≤ 1 := by
    apply le_trans (max_le ?_ ?_) hratio
    · calc
        U + hU ≤ |U| + |hU| :=
          (le_abs_self _).trans (abs_add_le _ _)
        _ ≤ C / p + C₀ / p :=
          add_le_add
            ((le_add_of_nonneg_right (abs_nonneg V)).trans hUV) hhU
        _ = (C + C₀) / p := by ring
    · exact div_nonneg (add_nonneg hC hC₀) hp0.le
  obtain ⟨hv, hdv⟩ := power_two_jet_domination hpp hxV
  obtain ⟨hu, hdu⟩ := power_two_jet_domination hqp hxU
  have hsum := hsecond U V hU hV hUV hhU hhV
  have hthree : 3 ≤ Real.exp p := by
    linarith [Real.add_one_le_exp p]
  calc
    _ ≤ 3 * Real.exp (-(M + 1) * p) := by
      linarith [hv, hu, hdv, hdu, hsum]
    _ ≤ Real.exp p * Real.exp (-(M + 1) * p) :=
      mul_le_mul_of_nonneg_right hthree (Real.exp_pos _).le
    _ = Real.exp (-M * p) := by
      rw [← Real.exp_add]
      congr 1
      ring

end RadialPower.Residual
