import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Algebraic auxiliary facts for planar_LE_20261011.tex.
These are NOT complete proofs of any numbered PDE theorem or lemma.
No PDE existence, regularity, concentration or asymptotic limit is assumed here.
-/

namespace PlanarAuxiliary

noncomputable def harmonicExponent (p q : ℝ) : ℝ := 2 * p * q / (p + q)

theorem harmonic_diagonal {p : ℝ} (hp : 0 < p) : harmonicExponent p p = p := by
  unfold harmonicExponent
  have h : p + p ≠ 0 := ne_of_gt (add_pos hp hp)
  apply (div_eq_iff h).2
  ring

theorem harmonic_positive {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < harmonicExponent p q := by
  unfold harmonicExponent
  positivity

theorem harmonic_le_twice_left {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    harmonicExponent p q ≤ 2 * p := by
  unfold harmonicExponent
  apply (div_le_iff₀ (add_pos hp hq)).2
  nlinarith [sq_nonneg p]

theorem harmonic_le_twice_right {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    harmonicExponent p q ≤ 2 * q := by
  unfold harmonicExponent
  apply (div_le_iff₀ (add_pos hp hq)).2
  nlinarith [sq_nonneg q]

theorem harmonic_ge_min {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    min p q ≤ harmonicExponent p q := by
  unfold harmonicExponent
  apply (le_div_iff₀ (add_pos hp hq)).2
  rcases le_total p q with h | h
  · rw [min_eq_left h]
    nlinarith [mul_nonneg (le_of_lt hp) (sub_nonneg.mpr h)]
  · rw [min_eq_right h]
    nlinarith [mul_nonneg (le_of_lt hq) (sub_nonneg.mpr h)]

theorem harmonic_le_twice_min {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    harmonicExponent p q ≤ 2 * min p q := by
  rcases le_total p q with h | h
  · rw [min_eq_left h]
    exact harmonic_le_twice_left hp hq
  · rw [min_eq_right h]
    exact harmonic_le_twice_right hp hq

-- The normalized peak-balance expression in the proof of Theorem 5.3.
theorem normalized_peak_balance_identity {p q x y : ℝ}
    (hden : p + q + 2 ≠ 0) :
    ((q + 1) / (p + q + 2)) * x -
      (1 - (q + 1) / (p + q + 2)) * y =
      ((q + 1) * x - (p + 1) * y) / (p + q + 2) := by
  field_simp
  ring

-- Algebraic rearrangement used in Corollary 5.2.
theorem ratio_bound_rearrangement {r a b d : ℝ}
    (ha : 1 / d < a)
    (h : r * a ≤ b + (r - 1) / d) :
    r ≤ (b - 1 / d) / (a - 1 / d) := by
  apply (le_div_iff₀ (sub_pos.mpr ha)).2
  have heq : (r - 1) / d = r * (1 / d) - 1 / d := by ring
  rw [heq] at h
  nlinarith

end PlanarAuxiliary

#print axioms PlanarAuxiliary.harmonic_diagonal
#print axioms PlanarAuxiliary.harmonic_positive
#print axioms PlanarAuxiliary.harmonic_le_twice_left
#print axioms PlanarAuxiliary.harmonic_le_twice_right
#print axioms PlanarAuxiliary.harmonic_ge_min
#print axioms PlanarAuxiliary.harmonic_le_twice_min
#print axioms PlanarAuxiliary.normalized_peak_balance_identity
#print axioms PlanarAuxiliary.ratio_bound_rearrangement
