import ResidualExteriorPowerBound
import ReducedC1CircleEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

noncomputable section

open Set Filter
open scoped Topology

namespace RadialPower.ReducedEquations

open ProjectionCell Residual

theorem scalar_circle_energy_uniform_epsilon_decay
    {k₀ k₁ D a : ℝ} (hk₀ : 0 < k₀) (hD : 0 ≤ D) (ha : 0 ≤ a) :
    ∃ P : ℝ, 0 < P ∧ ∀ p κ : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
      2 ≤ p ∧ 2 ≤ κ*p ∧ ∀ u v du dv : ℝ,
      |u| ≤ D/p → |v| ≤ D/p → |du| ≤ D/p → |dv| ≤ D/p →
      p^2 * |(max u 0)^(κ*p+1)/(κ*p+1)+(max v 0)^(p+1)/(p+1)| ≤
        (Real.exp (-(p*concentrationRate κ)))^a ∧
      p^2 * |(max u 0)^(κ*p)*du+(max v 0)^p*dv| ≤
        (Real.exp (-(p*concentrationRate κ)))^a := by
  obtain ⟨P₀, hP₀, hsmall⟩ :=
    uniform_small_pair_powers_potentials
      (C := 2 * D) (k₀ := k₀) (k₁ := k₁) (M := a)
      (by positivity) hk₀ ha
  have hlim₂ :
      Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-x)) atTop (𝓝 0) := by
    have hh :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1 : ℝ) (by norm_num)
    simpa only [Real.rpow_two, one_mul, neg_mul] using hh
  have hlim₁ :
      Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
    have hh :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 : ℝ) (by norm_num)
    simpa only [Real.rpow_one, one_mul, neg_mul] using hh
  have hlimD :
      Tendsto (fun x : ℝ => D * (x * Real.exp (-x))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim₁.const_mul D
  have hevent₂ :
      ∀ᶠ x : ℝ in atTop, x ^ 2 * Real.exp (-x) < 1 :=
    (tendsto_order.1 hlim₂).2 1 (by norm_num)
  have heventD :
      ∀ᶠ x : ℝ in atTop, D * (x * Real.exp (-x)) < 1 :=
    (tendsto_order.1 hlimD).2 1 (by norm_num)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 hevent₂
  obtain ⟨TD, hTD⟩ := eventually_atTop.1 heventD
  refine ⟨max P₀ (max T₂ TD), lt_of_lt_of_le hP₀ (le_max_left _ _), ?_⟩
  intro p κ hP hκ
  have hP₀p : P₀ ≤ p := (le_max_left _ _).trans hP
  have hT₂p : T₂ ≤ p :=
    (le_max_left T₂ TD).trans ((le_max_right P₀ (max T₂ TD)).trans hP)
  have hTDp : TD ≤ p :=
    (le_max_right T₂ TD).trans ((le_max_right P₀ (max T₂ TD)).trans hP)
  have habsorb₂ : p ^ 2 * Real.exp (-p) ≤ 1 := (hT₂ p hT₂p).le
  have habsorbD : D * (p * Real.exp (-p)) ≤ 1 := (hTD p hTDp).le
  obtain ⟨hp₂, hq₂, hfields⟩ := hsmall p κ hP₀p hκ
  refine ⟨hp₂, hq₂, ?_⟩
  intro u v du dv hu hv hdu hdv
  have hp : 0 < p := by linarith
  have hDp : 0 ≤ D / p := div_nonneg hD hp.le
  have hU : 0 ≤ max u 0 := le_max_right _ _
  have hV : 0 ≤ max v 0 := le_max_right _ _
  have hUb : max u 0 ≤ D / p :=
    max_le (le_trans (le_abs_self u) hu) hDp
  have hVb : max v 0 ≤ D / p :=
    max_le (le_trans (le_abs_self v) hv) hDp
  have hsum : max u 0 + max v 0 ≤ (2 * D) / p := by
    calc
      max u 0 + max v 0 ≤ D / p + D / p := add_le_add hUb hVb
      _ = (2 * D) / p := by ring
  obtain ⟨hU₁, hV₁, hpower, _⟩ := hfields (max u 0) (max v 0) hU hV hsum
  let E : ℝ := (Real.exp (-(p * concentrationRate κ))) ^ a
  let S : ℝ := (max u 0) ^ (κ * p) + (max v 0) ^ p
  have hE : 0 ≤ E := Real.rpow_nonneg (Real.exp_pos _).le _
  have hUp : 0 ≤ (max u 0) ^ (κ * p) := Real.rpow_nonneg hU _
  have hVp : 0 ≤ (max v 0) ^ p := Real.rpow_nonneg hV _
  have hS : 0 ≤ S := add_nonneg hUp hVp
  have hSE : S ≤ E * Real.exp (-p) := by
    dsimp [S, E]
    simpa only [add_comm] using hpower
  have hpotential :
      ∀ x q : ℝ, 0 ≤ x → x ≤ 1 → 2 ≤ q →
        x ^ (q + 1) / (q + 1) ≤ x ^ q := by
    intro x q hx hx₁ hq
    have hxpow : 0 ≤ x ^ (q + 1) := Real.rpow_nonneg hx _
    have hden : 0 < q + 1 := by linarith
    calc
      x ^ (q + 1) / (q + 1) ≤ x ^ (q + 1) :=
        (div_le_iff₀ hden).2
          (le_mul_of_one_le_right hxpow (by linarith))
      _ ≤ x ^ q :=
        Real.rpow_le_rpow_of_exponent_ge' hx hx₁ (by linarith) (by linarith)
  have hvalue :
      |(max u 0) ^ (κ * p + 1) / (κ * p + 1) +
        (max v 0) ^ (p + 1) / (p + 1)| ≤ S := by
    rw [abs_of_nonneg (add_nonneg
      (div_nonneg (Real.rpow_nonneg hU _) (by linarith))
      (div_nonneg (Real.rpow_nonneg hV _) (by linarith)))]
    exact add_le_add
      (hpotential (max u 0) (κ * p) hU hU₁ hq₂)
      (hpotential (max v 0) p hV hV₁ hp₂)
  have hvariation :
      |(max u 0) ^ (κ * p) * du + (max v 0) ^ p * dv| ≤ S * (D / p) := by
    calc
      |(max u 0) ^ (κ * p) * du + (max v 0) ^ p * dv| ≤
          |(max u 0) ^ (κ * p) * du| + |(max v 0) ^ p * dv| :=
        abs_add_le _ _
      _ = (max u 0) ^ (κ * p) * |du| + (max v 0) ^ p * |dv| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hUp, abs_of_nonneg hVp]
      _ ≤ (max u 0) ^ (κ * p) * (D / p) +
          (max v 0) ^ p * (D / p) :=
        add_le_add (mul_le_mul_of_nonneg_left hdu hUp)
          (mul_le_mul_of_nonneg_left hdv hVp)
      _ = S * (D / p) := by dsimp [S]; ring
  constructor
  · calc
      p ^ 2 * |(max u 0) ^ (κ * p + 1) / (κ * p + 1) +
          (max v 0) ^ (p + 1) / (p + 1)| ≤ p ^ 2 * S :=
        mul_le_mul_of_nonneg_left hvalue (sq_nonneg p)
      _ ≤ p ^ 2 * (E * Real.exp (-p)) :=
        mul_le_mul_of_nonneg_left hSE (sq_nonneg p)
      _ = E * (p ^ 2 * Real.exp (-p)) := by ring
      _ ≤ E * 1 := mul_le_mul_of_nonneg_left habsorb₂ hE
      _ = E := mul_one E
  · calc
      p ^ 2 * |(max u 0) ^ (κ * p) * du + (max v 0) ^ p * dv| ≤
          p ^ 2 * (S * (D / p)) :=
        mul_le_mul_of_nonneg_left hvariation (sq_nonneg p)
      _ = S * (D * p) := by
        field_simp
      _ ≤ (E * Real.exp (-p)) * (D * p) :=
        mul_le_mul_of_nonneg_right hSE (mul_nonneg hD hp.le)
      _ = E * (D * (p * Real.exp (-p))) := by ring
      _ ≤ E * 1 := mul_le_mul_of_nonneg_left habsorbD hE
      _ = E := mul_one E

end RadialPower.ReducedEquations
