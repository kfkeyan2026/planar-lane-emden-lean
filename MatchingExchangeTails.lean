import MatchingExchangeProfiles
import FinitePowerTail
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000

noncomputable section

open Set Filter RadialShooting
open scoped Topology

namespace RadialPower.MatchingExchange

theorem logarithmic_tail_coefficients_unique {a b c d R : ℝ}
    (h : ∀ r : ℝ, R ≤ r → 0 < r →
      -a * Real.log r + c = -b * Real.log r + d) :
    a = b ∧ c = d := by
  let r : ℝ := max R 1
  have hr1 : 1 ≤ r := le_max_right R 1
  have hrR : R ≤ r := le_max_left R 1
  have hr : 0 < r := by linarith
  have he : 1 ≤ Real.exp 1 :=
    Real.one_le_exp (by norm_num)
  have her : r ≤ Real.exp 1 * r := by
    nlinarith
  have herR : R ≤ Real.exp 1 * r := hrR.trans her
  have herpos : 0 < Real.exp 1 * r :=
    mul_pos (Real.exp_pos 1) hr
  have h₁ := h r hrR hr
  have h₂ := h (Real.exp 1 * r) herR herpos
  rw [Real.log_mul (Real.exp_pos 1).ne' hr.ne', Real.log_exp] at h₂
  have hab : a = b := by
    nlinarith
  refine ⟨hab, ?_⟩
  rw [hab] at h₁
  linarith

theorem exchanged_power_tail_data {p q s : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hs : -q < s)
    (a : PowerSolution p q s) :
    let C := 1 + s / q
    let D := C ^ ((q + 1) / (p + 1))
    let τ := C ^ (-(p * q - 1) / (2 * (p + 1)))
    ∀ b : PowerSolution q p (p * (D⁻¹ - 1)),
      massA b = massB a / D ∧ massB b = massA a / C ∧
      tailC b = (tailD a + p - massB a * Real.log τ) / D - p ∧
      tailD b = (tailC a + q - massA a * Real.log τ) / C - q := by
  let C : ℝ := 1 + s / q
  let D : ℝ := C ^ ((q + 1) / (p + 1))
  let τ : ℝ := C ^ (-(p * q - 1) / (2 * (p + 1)))
  change ∀ b : PowerSolution q p (p * (D⁻¹ - 1)),
    massA b = massB a / D ∧ massB b = massA a / C ∧
    tailC b = (tailD a + p - massB a * Real.log τ) / D - p ∧
    tailD b = (tailC a + q - massA a * Real.log τ) / C - q
  obtain ⟨_, _, hτ, _, _, hshape⟩ := exchange_factors hp hq hs
  change 0 < τ at hτ
  change -p < p * (D⁻¹ - 1) at hshape
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨_, _, _, _, _, _, Ra, _, ha⟩ :=
    a.exact_logarithmic_tail hp0 hq0 hs
  have hex := exchanged_power_solution_unique hp hq hs a
  change ∀ b : PowerSolution q p (p * (D⁻¹ - 1)), ∀ r ≥ 0,
    b.u r = (a.v (τ * r) + p) / D - p ∧
    b.v r = (a.u (τ * r) + q) / C - q at hex
  intro b
  obtain ⟨_, _, _, _, _, _, Rb, _, hb⟩ :=
    b.exact_logarithmic_tail hq0 hp0 hshape
  have hequalities :
      ∀ r : ℝ, max Rb (Ra / τ) ≤ r → 0 < r →
        (-massA b * Real.log r + tailC b =
          -(massB a / D) * Real.log r +
            ((tailD a + p - massB a * Real.log τ) / D - p)) ∧
        (-massB b * Real.log r + tailD b =
          -(massA a / C) * Real.log r +
            ((tailC a + q - massA a * Real.log τ) / C - q)) := by
    intro r hr hrpos
    have hrb : Rb ≤ r := (le_max_left Rb (Ra / τ)).trans hr
    have hraDiv : Ra / τ ≤ r :=
      (le_max_right Rb (Ra / τ)).trans hr
    have hra : Ra ≤ τ * r := by
      have hh := (div_le_iff₀ hτ).mp hraDiv
      simpa only [mul_comm] using hh
    have hau := (ha (τ * r) hra).2.2.2.2.1
    have hav := (ha (τ * r) hra).2.2.2.2.2
    have hbu := (hb r hrb).2.2.2.2.1
    have hbv := (hb r hrb).2.2.2.2.2
    obtain ⟨hexu, hexv⟩ := hex b r hrpos.le
    have hlog : Real.log (τ * r) = Real.log τ + Real.log r :=
      Real.log_mul hτ.ne' hrpos.ne'
    constructor
    · calc
        -massA b * Real.log r + tailC b = b.u r := hbu.symm
        _ = (a.v (τ * r) + p) / D - p := hexu
        _ = (-massB a * (Real.log τ + Real.log r) + tailD a + p) /
              D - p := by rw [hav, hlog]
        _ = -(massB a / D) * Real.log r +
              ((tailD a + p - massB a * Real.log τ) / D - p) := by
          ring
    · calc
        -massB b * Real.log r + tailD b = b.v r := hbv.symm
        _ = (a.u (τ * r) + q) / C - q := hexv
        _ = (-massA a * (Real.log τ + Real.log r) + tailC a + q) /
              C - q := by rw [hau, hlog]
        _ = -(massA a / C) * Real.log r +
              ((tailC a + q - massA a * Real.log τ) / C - q) := by
          ring
  have hu := logarithmic_tail_coefficients_unique
    (fun r hr hrpos => (hequalities r hr hrpos).1)
  have hv := logarithmic_tail_coefficients_unique
    (fun r hr hrpos => (hequalities r hr hrpos).2)
  exact ⟨hu.1, hv.1, hu.2, hv.2⟩

end RadialPower.MatchingExchange
