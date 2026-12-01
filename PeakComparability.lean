import PeakLemma
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter
open scoped Topology

namespace PlanarPDE

/-- Rearrangement of the logarithmic balance, using log r ≤ r-1. -/
lemma explicit_ratio_bound_of_log_balance
    {a b P Q A B : ℝ} (ha : 0 < a) (hP : 0 < P) (hQ : 0 < Q)
    (hA : a ≤ A) (hB : B ≤ b)
    (hbalance : Q * A - P * B ≤ Real.log (Q / P))
    (hlarge : 1 / a < P) :
    Q / P ≤ (b - 1 / P) / (a - 1 / P) := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hQ hP)
  have hQA := mul_le_mul_of_nonneg_left hA hQ.le
  have hPB := mul_le_mul_of_nonneg_left hB hP.le
  have hmain : Q * a - P * b ≤ Q / P - 1 := by linarith
  have hscaled : Q / P * a - b ≤ (Q / P - 1) / P := by
    apply (le_div_iff₀ hP).mpr
    have heq : (Q / P * a - b) * P = Q * a - P * b := by
      field_simp
    rw [heq]
    exact hmain
  have hden : 0 < a - 1 / P := sub_pos.mpr ((one_div_lt ha hP).mp hlarge)
  apply (le_div_iff₀ hden).mpr
  have heq : Q / P * (a - 1 / P) =
      (Q / P * a - b) - (Q / P - 1) / P + (b - 1 / P) := by ring
  rw [heq]
  linarith [hscaled]

/-- The manuscript's explicit bound in the ordered case, for actual PDE
solutions. Only the peak bounds and the stated size threshold are inputs. -/
theorem Solution.exponent_ratio_bound_ordered {D : Domain} {p q ε K : ℝ}
    (s : Solution D p q) (hp : 1 < p) (hpq : p ≤ q) (hε : 0 < ε)
    (hM : 1 + ε ≤ uniformNorm D s.u) (hN : uniformNorm D s.v ≤ K)
    (hlarge : 1 / Real.log (1 + ε) < p + 1) :
    (q + 1) / (p + 1) ≤
      (Real.log K - 1 / (p + 1)) / (Real.log (1 + ε) - 1 / (p + 1)) := by
  have hbase : 0 < 1 + ε := by linarith
  have ha : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hNpos : 0 < uniformNorm D s.v := by
    rw [s.uniformNorm_v]
    exact peak_pos D s.continuous_v s.positive_v
  have hbal := (s.pde_log_balance_ordered hp hpq).2
  rw [← s.uniformNorm_u, ← s.uniformNorm_v] at hbal
  exact explicit_ratio_bound_of_log_balance ha (by linarith) (by linarith)
    (Real.log_le_log hbase hM) (Real.log_le_log hNpos hN) hbal hlarge

/-- The exact explicit exponent-ratio bound of Corollary 5.2, including
both possible exponent orderings. -/
theorem Solution.exponent_ratio_explicit_bound {D : Domain} {p q ε K : ℝ}
    (s : Solution D p q) (hp : 1 < p) (hq : 1 < q) (hε : 0 < ε)
    (hM : 1 + ε ≤ uniformNorm D s.u ∧ uniformNorm D s.u ≤ K)
    (hN : 1 + ε ≤ uniformNorm D s.v ∧ uniformNorm D s.v ≤ K)
    (hlarge : 1 / Real.log (1 + ε) < min p q + 1) :
    (max p q + 1) / (min p q + 1) ≤
      (Real.log K - 1 / (min p q + 1)) /
        (Real.log (1 + ε) - 1 / (min p q + 1)) := by
  rcases le_total p q with hpq | hqp
  · simpa only [max_eq_right hpq, min_eq_left hpq] using
      s.exponent_ratio_bound_ordered hp hpq hε hM.1 hN.2
        (by simpa only [min_eq_left hpq] using hlarge)
  · simpa only [max_eq_left hqp, min_eq_right hqp, Solution.exchange] using
      s.exchange.exponent_ratio_bound_ordered hq hqp hε hN.1 hM.2
        (by simpa only [min_eq_right hqp] using hlarge)

/-- Once the reciprocal threshold is at most half the lower logarithmic
height, the symmetric shifted ratio has a constant depending only on the
height interval. -/
theorem Solution.exponent_ratio_uniform_bound {D : Domain} {p q ε K : ℝ}
    (s : Solution D p q) (hp : 1 < p) (hq : 1 < q) (hε : 0 < ε)
    (hM : 1 + ε ≤ uniformNorm D s.u ∧ uniformNorm D s.u ≤ K)
    (hN : 1 + ε ≤ uniformNorm D s.v ∧ uniformNorm D s.v ≤ K)
    (hsmall : 1 / (min p q + 1) ≤ Real.log (1 + ε) / 2) :
    (max p q + 1) / (min p q + 1) ≤ 2 * Real.log K / Real.log (1 + ε) := by
  let a := Real.log (1 + ε)
  let b := Real.log K
  let d := min p q + 1
  have ha : 0 < a := Real.log_pos (by linarith)
  have hab : a ≤ b := Real.log_le_log (by linarith : 0 < 1 + ε) (hM.1.trans hM.2)
  have hb : 0 ≤ b := ha.le.trans hab
  have hd : 0 < d := by dsimp [d]; have := lt_min hp hq; linarith
  have hδ : 0 ≤ 1 / d := one_div_nonneg.mpr hd.le
  have hsmall' : 1 / d ≤ a / 2 := hsmall
  have hlt : 1 / d < a := by linarith
  have hlarge : 1 / a < d := (one_div_lt ha hd).mpr hlt
  have hexp := s.exponent_ratio_explicit_bound hp hq hε hM hN hlarge
  refine hexp.trans ?_
  change (b - 1 / d) / (a - 1 / d) ≤ 2 * b / a
  apply (div_le_div_iff₀ (by linarith : 0 < a - 1 / d) ha).mpr
  have hprod := mul_nonneg hb (show 0 ≤ a - 2 * (1 / d) by linarith)
  have hprod' := mul_nonneg ha.le hδ
  nlinarith

lemma abs_log_shifted_ratio_le {p q C : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hbound : (max p q + 1) / (min p q + 1) ≤ C) :
    |Real.log ((q + 1) / (p + 1))| ≤ C := by
  have hpp : 0 < p + 1 := by linarith
  have hqq : 0 < q + 1 := by linarith
  rcases le_total p q with hpq | hqp
  · rw [max_eq_right hpq, min_eq_left hpq] at hbound
    have hratio : 1 ≤ (q + 1) / (p + 1) := (one_le_div hpp).mpr (by linarith)
    rw [abs_of_nonneg (Real.log_nonneg hratio)]
    exact (Real.log_le_sub_one_of_pos (div_pos hqq hpp)).trans (by linarith)
  · rw [max_eq_left hqp, min_eq_right hqp] at hbound
    have hratio : 1 ≤ (p + 1) / (q + 1) := (one_le_div hqq).mpr (by linarith)
    have hflip : Real.log ((q + 1) / (p + 1)) = -Real.log ((p + 1) / (q + 1)) := by
      rw [Real.log_div hqq.ne' hpp.ne', Real.log_div hpp.ne' hqq.ne']
      ring
    rw [hflip, abs_neg, abs_of_nonneg (Real.log_nonneg hratio)]
    exact (Real.log_le_sub_one_of_pos (div_pos hpp hqq)).trans (by linarith)

/-- Directly remove the +1 shifts in the logarithmic balance. -/
lemma ratio_log_error_bound {p q a b C A B : ℝ}
    (hp : 0 < p) (ha : 0 < a) (hA : a ≤ A) (hAb : A ≤ b)
    (hB : 0 ≤ B) (hBb : B ≤ b)
    (hbalance : |(q + 1) * A - (p + 1) * B| ≤ C) :
    |q / p - B / A| ≤ ((C + 2 * b) / a) * (1 / p) := by
  have hApos : 0 < A := ha.trans_le hA
  have hnum : |q * A - p * B| ≤ C + 2 * b := by
    calc
      |q * A - p * B| = |((q + 1) * A - (p + 1) * B) + (B - A)| := by
        congr 1
        ring
      _ ≤ |(q + 1) * A - (p + 1) * B| + |B - A| := abs_add_le _ _
      _ ≤ C + (|B| + |A|) := add_le_add hbalance (abs_sub _ _)
      _ ≤ C + 2 * b := by rw [abs_of_nonneg hB, abs_of_pos hApos]; linarith
  have hnum0 : 0 ≤ C + 2 * b := (abs_nonneg _).trans hnum
  have heq : q / p - B / A = (q * A - p * B) / (p * A) := by
    field_simp
  rw [heq, abs_div, abs_of_pos (mul_pos hp hApos)]
  apply (div_le_iff₀ (mul_pos hp hApos)).mpr
  have hmul := mul_le_mul_of_nonneg_left hA (div_nonneg hnum0 ha.le)
  rw [div_mul_cancel₀ _ ha.ne'] at hmul
  calc
    |q * A - p * B| ≤ C + 2 * b := hnum
    _ ≤ (C + 2 * b) / a * A := hmul
    _ = ((C + 2 * b) / a) * (1 / p) * (p * A) := by field_simp

/-- Explicit constants depend only on the fixed peak interval. -/
noncomputable def peakRatioConstant (ε K : ℝ) : ℝ :=
  4 * Real.log K / Real.log (1 + ε)

noncomputable def peakLogErrorConstant (ε K : ℝ) : ℝ :=
  (2 * Real.log K / Real.log (1 + ε) + 2 * Real.log K) / Real.log (1 + ε)

lemma ratios_le_twice_of_shifted_bound {p q C : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hC : 0 ≤ C)
    (hbound : (max p q + 1) / (min p q + 1) ≤ C) :
    q / p ≤ 2 * C ∧ p / q ≤ 2 * C := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hd : 0 < min p q + 1 := by have := lt_min hp hq; linarith
  have hmain := (div_le_iff₀ hd).mp hbound
  have hq' : q + 1 ≤ C * (p + 1) := calc
    q + 1 ≤ max p q + 1 := by linarith [le_max_right p q]
    _ ≤ C * (min p q + 1) := hmain
    _ ≤ C * (p + 1) := mul_le_mul_of_nonneg_left
      (by linarith [min_le_left p q]) hC
  have hp' : p + 1 ≤ C * (q + 1) := calc
    p + 1 ≤ max p q + 1 := by linarith [le_max_left p q]
    _ ≤ C * (min p q + 1) := hmain
    _ ≤ C * (q + 1) := mul_le_mul_of_nonneg_left
      (by linarith [min_le_right p q]) hC
  constructor
  · apply (div_le_iff₀ hp0).mpr
    nlinarith [mul_nonneg hC (show 0 ≤ p - 1 by linarith)]
  · apply (div_le_iff₀ hq0).mpr
    nlinarith [mul_nonneg hC (show 0 ≤ q - 1 by linarith)]

/-- Pointwise quantitative error estimate before taking a sequence limit. -/
theorem Solution.exponent_ratio_log_error {D : Domain} {p q ε K : ℝ}
    (s : Solution D p q) (hp : 1 < p) (hq : 1 < q) (hε : 0 < ε)
    (hM : 1 + ε ≤ uniformNorm D s.u ∧ uniformNorm D s.u ≤ K)
    (hN : 1 + ε ≤ uniformNorm D s.v ∧ uniformNorm D s.v ≤ K)
    (hsmall : 1 / (min p q + 1) ≤ Real.log (1 + ε) / 2) :
    |q / p - Real.log (uniformNorm D s.v) / Real.log (uniformNorm D s.u)| ≤
      peakLogErrorConstant ε K * (1 / p) := by
  have hbase : 0 < 1 + ε := by linarith
  have ha : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hMA := Real.log_le_log hbase hM.1
  have hNB := Real.log_le_log hbase hN.1
  have hMp : 0 < uniformNorm D s.u := hbase.trans_le hM.1
  have hNp : 0 < uniformNorm D s.v := hbase.trans_le hN.1
  have hlog := abs_log_shifted_ratio_le hp hq
    (s.exponent_ratio_uniform_bound hp hq hε hM hN hsmall)
  exact ratio_log_error_bound (by linarith) ha hMA (Real.log_le_log hMp hM.2)
    (ha.le.trans hNB) (Real.log_le_log hNp hN.2)
    ((s.pde_log_balance_general hp hq).1.trans hlog)

lemma inverse_min_shift_le_half {a p q : ℝ} (ha : 0 < a)
    (hp : 2 / a ≤ p) (hq : 2 / a ≤ q) :
    1 / (min p q + 1) ≤ a / 2 := by
  have hmin : 2 / a ≤ min p q := le_min hp hq
  have hd : 0 < min p q + 1 := by have := div_pos (by norm_num : (0 : ℝ) < 2) ha; linarith
  apply (one_div_le hd (half_pos ha)).mpr
  calc
    1 / (a / 2) = 2 / a := by field_simp
    _ ≤ min p q + 1 := by linarith

lemma peak_ratio_constants_pos {ε K : ℝ} (hε : 0 < ε) (hK : 1 + ε ≤ K) :
    0 < peakRatioConstant ε K ∧ 0 < peakLogErrorConstant ε K := by
  have ha : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hb : 0 < Real.log K := Real.log_pos (by linarith)
  dsimp [peakRatioConstant, peakLogErrorConstant]
  constructor <;> positivity

/-- The size condition needed for the pointwise bounds is a consequence of
p_n,q_n tending to infinity, not an assumed comparability conclusion. -/
lemma eventually_comparability_threshold {p q : ℕ → ℝ} {ε : ℝ}
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop) (hε : 0 < ε) :
    ∀ᶠ n in atTop, 1 < p n ∧ 1 < q n ∧
      1 / (min (p n) (q n) + 1) ≤ Real.log (1 + ε) / 2 := by
  have ha : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  filter_upwards [hp.eventually_gt_atTop 1, hq.eventually_gt_atTop 1,
    hp.eventually_ge_atTop (2 / Real.log (1 + ε)),
    hq.eventually_ge_atTop (2 / Real.log (1 + ε))] with n hpn hqn hpl hql
  exact ⟨hpn, hqn, inverse_min_shift_le_half ha hpl hql⟩

/-- Comparability of the original exponents, with a constant fixed solely
by ε and K and with no exponent-ratio bound among the hypotheses. -/
theorem exponents_comparable_from_peaks {D : Domain} {p q : ℕ → ℝ} {ε K : ℝ}
    (s : ∀ n, Solution D (p n) (q n))
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hε : 0 < ε) (hK : 1 + ε ≤ K)
    (hM : ∀ n, 1 + ε ≤ uniformNorm D (s n).u ∧ uniformNorm D (s n).u ≤ K)
    (hN : ∀ n, 1 + ε ≤ uniformNorm D (s n).v ∧ uniformNorm D (s n).v ≤ K) :
    0 < peakRatioConstant ε K ∧
      ∀ᶠ n in atTop, 1 / peakRatioConstant ε K ≤ q n / p n ∧
        q n / p n ≤ peakRatioConstant ε K := by
  have hC := (peak_ratio_constants_pos hε hK).1
  refine ⟨hC, ?_⟩
  filter_upwards [eventually_comparability_threshold hp hq hε] with n hn
  have ha : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hb : 0 < Real.log K := Real.log_pos (by linarith)
  have hratios := ratios_le_twice_of_shifted_bound hn.1 hn.2.1
    (by positivity : 0 ≤ 2 * Real.log K / Real.log (1 + ε))
    ((s n).exponent_ratio_uniform_bound hn.1 hn.2.1 hε (hM n) (hN n) hn.2.2)
  have heq : 2 * (2 * Real.log K / Real.log (1 + ε)) = peakRatioConstant ε K := by
    dsimp [peakRatioConstant]
    ring
  rw [heq] at hratios
  refine ⟨?_, hratios.1⟩
  have hpn : 0 < p n := by linarith [hn.1]
  have hqn : 0 < q n := by linarith [hn.2.1]
  apply (div_le_div_iff₀ hC hpn).mpr
  have hrev := (div_le_iff₀ hqn).mp hratios.2
  nlinarith

/-- An explicit eventual O(1/p_n) estimate, with its constant depending
only on ε,K. This is the quantitative form of the last corollary assertion. -/
theorem exponent_ratio_log_peaks_error_eventually
    {D : Domain} {p q : ℕ → ℝ} {ε K : ℝ}
    (s : ∀ n, Solution D (p n) (q n))
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hε : 0 < ε)
    (hM : ∀ n, 1 + ε ≤ uniformNorm D (s n).u ∧ uniformNorm D (s n).u ≤ K)
    (hN : ∀ n, 1 + ε ≤ uniformNorm D (s n).v ∧ uniformNorm D (s n).v ≤ K) :
    ∀ᶠ n in atTop,
      |q n / p n - Real.log (uniformNorm D (s n).v) / Real.log (uniformNorm D (s n).u)| ≤
        peakLogErrorConstant ε K * (1 / p n) := by
  filter_upwards [eventually_comparability_threshold hp hq hε] with n hn
  exact (s n).exponent_ratio_log_error hn.1 hn.2.1 hε (hM n) (hN n) hn.2.2

/-- The genuine Big-O assertion of Corollary 5.2 for a sequence of positive
classical PDE solutions whose two infinity norms stay in [1+ε,K]. -/
theorem exponent_ratio_log_peaks_bigO {D : Domain} {p q : ℕ → ℝ} {ε K : ℝ}
    (s : ∀ n, Solution D (p n) (q n))
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hε : 0 < ε)
    (hM : ∀ n, 1 + ε ≤ uniformNorm D (s n).u ∧ uniformNorm D (s n).u ≤ K)
    (hN : ∀ n, 1 + ε ≤ uniformNorm D (s n).v ∧ uniformNorm D (s n).v ≤ K) :
    (fun n => q n / p n - Real.log (uniformNorm D (s n).v) / Real.log (uniformNorm D (s n).u))
      =O[atTop] (fun n => 1 / p n) := by
  apply Asymptotics.IsBigO.of_bound (peakLogErrorConstant ε K)
  filter_upwards [exponent_ratio_log_peaks_error_eventually s hp hq hε hM hN,
    hp.eventually_gt_atTop 0] with n hn hpn
  simpa only [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpn)] using hn

/-- Corollary 5.2 in one statement: the exact finite-index bound, eventual
comparability of the exponents, and the logarithmic peak-ratio Big-O formula.
The exponents p_n,q_n>1 are the manuscript's standing power assumptions. -/
theorem pde_comparable_from_peaks {D : Domain} {p q : ℕ → ℝ} {ε K : ℝ}
    (s : ∀ n, Solution D (p n) (q n))
    (hp1 : ∀ n, 1 < p n) (hq1 : ∀ n, 1 < q n)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hε : 0 < ε) (hK : 1 + ε ≤ K)
    (hM : ∀ n, 1 + ε ≤ uniformNorm D (s n).u ∧ uniformNorm D (s n).u ≤ K)
    (hN : ∀ n, 1 + ε ≤ uniformNorm D (s n).v ∧ uniformNorm D (s n).v ≤ K) :
    (∀ n, 1 / Real.log (1 + ε) < min (p n) (q n) + 1 →
      (max (p n) (q n) + 1) / (min (p n) (q n) + 1) ≤
        (Real.log K - 1 / (min (p n) (q n) + 1)) /
          (Real.log (1 + ε) - 1 / (min (p n) (q n) + 1))) ∧
    (0 < peakRatioConstant ε K ∧
      ∀ᶠ n in atTop, 1 / peakRatioConstant ε K ≤ q n / p n ∧
        q n / p n ≤ peakRatioConstant ε K) ∧
    ((fun n => q n / p n - Real.log (uniformNorm D (s n).v) / Real.log (uniformNorm D (s n).u))
      =O[atTop] (fun n => 1 / p n)) := by
  exact ⟨fun n hn => (s n).exponent_ratio_explicit_bound (hp1 n) (hq1 n) hε (hM n) (hN n) hn,
    exponents_comparable_from_peaks s hp hq hε hK hM hN,
    exponent_ratio_log_peaks_bigO s hp hq hε hM hN⟩

end PlanarPDE

#print axioms PlanarPDE.Solution.exponent_ratio_explicit_bound




#print axioms PlanarPDE.exponents_comparable_from_peaks
#print axioms PlanarPDE.exponent_ratio_log_peaks_error_eventually
#print axioms PlanarPDE.exponent_ratio_log_peaks_bigO



#print axioms PlanarPDE.pde_comparable_from_peaks

