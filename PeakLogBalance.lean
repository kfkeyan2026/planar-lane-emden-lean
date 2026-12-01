import PlanarPDE

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace PlanarPDE

/-- Pure algebra helper. The power inequalities are explicit hypotheses;
this statement does not by itself claim a PDE comparison theorem. -/
theorem log_balance_of_power_sandwich
    {M N r a b : ℝ} (hM : 0 < M) (hN : 0 < N) (hr : 0 < r)
    (hlower : N ^ a ≤ M ^ b) (hupper : M ^ b ≤ r * N ^ a) :
    0 ≤ b * Real.log M - a * Real.log N ∧
      b * Real.log M - a * Real.log N ≤ Real.log r := by
  have hlo := Real.log_le_log (Real.rpow_pos_of_pos hN a) hlower
  rw [Real.log_rpow hN, Real.log_rpow hM] at hlo
  have hhi := Real.log_le_log (Real.rpow_pos_of_pos hM b) hupper
  rw [Real.log_rpow hM, Real.log_mul hr.ne' (Real.rpow_pos_of_pos hN a).ne',
    Real.log_rpow hN] at hhi
  constructor <;> linarith

/-- Ordered logarithmic balance from the explicit maximum-power sandwich.
The PDE proof supplying that sandwich is separate. -/
theorem peak_log_balance_ordered
    {M N p q : ℝ} (hM : 0 < M) (hN : 0 < N) (hp : 1 < p) (hpq : p ≤ q)
    (hlower : N ^ (p + 1) ≤ M ^ (q + 1))
    (hupper : M ^ (q + 1) ≤ ((q + 1) / (p + 1)) * N ^ (p + 1)) :
    0 ≤ (q + 1) * Real.log M - (p + 1) * Real.log N ∧
      (q + 1) * Real.log M - (p + 1) * Real.log N ≤
        Real.log ((q + 1) / (p + 1)) := by
  apply log_balance_of_power_sandwich hM hN _ hlower hupper
  apply div_pos <;> linarith

/-- The arbitrary-exponent logarithmic estimate from the two ordered
sandwiches. The final two implications express that the balance has the
sign of q-p or is zero; together they force zero when p=q. -/
theorem peak_log_balance_general
    {M N p q : ℝ} (hM : 0 < M) (hN : 0 < N) (hp : 1 < p) (hq : 1 < q)
    (hordered : p ≤ q →
      N ^ (p + 1) ≤ M ^ (q + 1) ∧
      M ^ (q + 1) ≤ ((q + 1) / (p + 1)) * N ^ (p + 1))
    (hexchanged : q ≤ p →
      M ^ (q + 1) ≤ N ^ (p + 1) ∧
      N ^ (p + 1) ≤ ((p + 1) / (q + 1)) * M ^ (q + 1)) :
    |(q + 1) * Real.log M - (p + 1) * Real.log N| ≤
        |Real.log ((q + 1) / (p + 1))| ∧
      (p ≤ q → 0 ≤ (q + 1) * Real.log M - (p + 1) * Real.log N) ∧
      (q ≤ p → (q + 1) * Real.log M - (p + 1) * Real.log N ≤ 0) := by
  have hforward (hpq : p ≤ q) :=
    peak_log_balance_ordered hM hN hp hpq (hordered hpq).1 (hordered hpq).2
  have hreverse (hqp : q ≤ p) :=
    peak_log_balance_ordered hN hM hq hqp (hexchanged hqp).1 (hexchanged hqp).2
  have hpp : p + 1 ≠ 0 := by linarith
  have hqq : q + 1 ≠ 0 := by linarith
  have hlogflip : Real.log ((p + 1) / (q + 1)) =
      -Real.log ((q + 1) / (p + 1)) := by
    rw [Real.log_div hpp hqq, Real.log_div hqq hpp]
    ring
  refine ⟨?_, fun hpq => (hforward hpq).1, ?_⟩
  · rcases le_total p q with hpq | hqp
    · have h := hforward hpq
      rw [abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]
      exact h.2
    · have h := hreverse hqp
      rw [hlogflip] at h
      have hD : (q + 1) * Real.log M - (p + 1) * Real.log N ≤ 0 := by linarith [h.1]
      have hR : Real.log ((q + 1) / (p + 1)) ≤ 0 := by linarith [h.1, h.2]
      rw [abs_of_nonpos hD, abs_of_nonpos hR]
      linarith [h.2]
  · intro hqp
    have h := (hreverse hqp).1
    linarith

end PlanarPDE

#print axioms PlanarPDE.log_balance_of_power_sandwich
#print axioms PlanarPDE.peak_log_balance_ordered
#print axioms PlanarPDE.peak_log_balance_general
