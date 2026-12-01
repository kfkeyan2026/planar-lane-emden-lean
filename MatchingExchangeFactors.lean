import FinitePowerSource
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000

namespace RadialPower.MatchingExchange

noncomputable section

theorem exchange_factors {p q s : ℝ} (hp : 1 < p) (hq : 1 < q) (hs : -q < s) :
    let C := 1+s/q
    let D := C^((q+1)/(p+1))
    let τ := C^(-(p*q-1)/(2*(p+1)))
    0<C ∧ 0<D ∧ 0<τ ∧ τ^2*C^q/D=1 ∧ τ^2*D^p/C=1 ∧
      -p < p*(D⁻¹-1) := by
  dsimp only
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hp1 : p + 1 ≠ 0 := by linarith
  have hC : 0 < 1 + s / q := by
    have hh : -1 < s / q := (lt_div_iff₀ hq0).mpr (by linarith)
    linarith
  have hD : 0 < (1 + s / q) ^ ((q + 1) / (p + 1)) :=
    Real.rpow_pos_of_pos hC _
  have hτ : 0 < (1 + s / q) ^ (-(p * q - 1) / (2 * (p + 1))) :=
    Real.rpow_pos_of_pos hC _
  have hsq :
      ((1 + s / q) ^ (-(p * q - 1) / (2 * (p + 1)))) ^ 2 =
        (1 + s / q) ^ ((-(p * q - 1) / (2 * (p + 1))) * 2) := by
    rw [Real.rpow_mul hC.le, Real.rpow_two]
  have hU :
      ((1 + s / q) ^ (-(p * q - 1) / (2 * (p + 1)))) ^ 2 *
          (1 + s / q) ^ q =
        (1 + s / q) ^ ((q + 1) / (p + 1)) := by
    rw [hsq, ← Real.rpow_add hC]
    congr 1
    field_simp
    ring
  have hV :
      ((1 + s / q) ^ (-(p * q - 1) / (2 * (p + 1)))) ^ 2 *
          ((1 + s / q) ^ ((q + 1) / (p + 1))) ^ p =
        1 + s / q := by
    rw [hsq, ← Real.rpow_mul hC.le, ← Real.rpow_add hC]
    have he :
        (-(p * q - 1) / (2 * (p + 1))) * 2 +
          ((q + 1) / (p + 1)) * p = 1 := by
      field_simp
      ring
    rw [he, Real.rpow_one]
  refine ⟨hC, hD, hτ, ?_, ?_, ?_⟩
  · rw [hU, div_self hD.ne']
  · rw [hV, div_self hC.ne']
  · have hh := mul_pos hp0 (inv_pos.mpr hD)
    nlinarith

theorem powerSource_affine_exchange {m C : ℝ} (hm : 0 < m) (hC : 0 < C) (z : ℝ) :
    powerSource m ((z+m)/C-m)=C^(-m)*powerSource m z := by
  have he : 1 + ((z + m) / C - m) / m = (1 + z / m) / C := by
    field_simp
    ring
  have hmax :
      max ((1 + z / m) / C) 0 = max (1 + z / m) 0 / C := by
    by_cases hz : 0 ≤ 1 + z / m
    · rw [max_eq_left hz, max_eq_left (div_nonneg hz hC.le)]
    · have hz' : 1 + z / m ≤ 0 := le_of_not_ge hz
      rw [max_eq_right hz', max_eq_right (div_nonpos_of_nonpos_of_nonneg hz' hC.le),
        zero_div]
  unfold powerSource
  rw [he, hmax, Real.div_rpow (le_max_right _ _) hC.le,
    Real.rpow_neg hC.le]
  ring

theorem exchanged_amplitude_balances {p q δ A B C D τ : ℝ}
    (_hp : 0 < p) (_hq : 0 < q) (_hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hD : 0 < D) (_hτ : 0 < τ)
    (hscaleU : τ^2*C^q/D=1) (hscaleV : τ^2*D^p/C=1)
    (hbalU : δ^2*q*B^p/A=1) (hbalV : δ^2*p*A^q/B=1) :
    (τ*δ)^2*p*(A*C)^q/(B*D)=1 ∧
      (τ*δ)^2*q*(B*D)^p/(A*C)=1 := by
  constructor
  · calc
      (τ * δ) ^ 2 * p * (A * C) ^ q / (B * D) =
          (τ ^ 2 * C ^ q / D) * (δ ^ 2 * p * A ^ q / B) := by
        rw [Real.mul_rpow hA.le hC.le]
        field_simp
      _ = 1 := by rw [hscaleU, hbalV, mul_one]
  · calc
      (τ * δ) ^ 2 * q * (B * D) ^ p / (A * C) =
          (τ ^ 2 * D ^ p / C) * (δ ^ 2 * q * B ^ p / A) := by
        rw [Real.mul_rpow hB.le hD.le]
        field_simp
      _ = 1 := by rw [hscaleV, hbalU, mul_one]

end

end RadialPower.MatchingExchange
