import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable section

open Filter
open scoped Topology

namespace PlanarPDE.AllPathSourceRobin

theorem mass_comparison_of_product_bound
    {I : Type*} {l : Filter I}
    {E sig alpha beta : I → Real} {c C : Real}
    (hc : 0 < c) (hC : 0 < C)
    (hE : ∀ n, 0 < E n) (hsig : ∀ n, 0 < sig n)
    (ha : ∀ n, 0 ≤ alpha n) (hb : ∀ n, 0 ≤ beta n)
    (hratio : Tendsto (fun n => E n / sig n) l (nhds c))
    (hupper : ∀ᶠ n in l, alpha n ≤ 2 * E n ∧ beta n ≤ 2 * E n)
    (hproduct : ∀ᶠ n in l, sig n * E n ≤ C * alpha n * beta n) :
    ∃ d : Real, 0 < d ∧ ∀ᶠ n in l,
      d * E n ≤ alpha n ∧ d * E n ≤ beta n ∧
      alpha n ≤ 2 * E n ∧ beta n ≤ 2 * E n := by
  have hK : 0 < 4 * C * c :=
    mul_pos (mul_pos (by norm_num) hC) hc
  have hratio_event : ∀ᶠ n in l, E n / sig n < 2 * c :=
    hratio.eventually (gt_mem_nhds (show c < 2 * c by linarith))
  refine ⟨1 / (4 * C * c), div_pos (by norm_num) hK, ?_⟩
  filter_upwards [hratio_event, hupper, hproduct] with n hn_ratio hn_upper hn_product
  have hEsig : E n ≤ (2 * c) * sig n :=
    (div_le_iff₀ (hsig n)).mp (le_of_lt hn_ratio)
  have hsig_alpha : sig n ≤ 2 * C * alpha n := by
    have hmul : sig n * E n ≤ (2 * C * alpha n) * E n := by
      calc
        sig n * E n ≤ C * alpha n * beta n := hn_product
        _ ≤ (C * alpha n) * (2 * E n) :=
          mul_le_mul_of_nonneg_left hn_upper.2
            (mul_nonneg (le_of_lt hC) (ha n))
        _ = (2 * C * alpha n) * E n := by ring
    by_contra h
    have hpos : 0 < (sig n - 2 * C * alpha n) * E n :=
      mul_pos (sub_pos.mpr (lt_of_not_ge h)) (hE n)
    nlinarith only [hmul, hpos]
  have hsig_beta : sig n ≤ 2 * C * beta n := by
    have hmul : sig n * E n ≤ (2 * C * beta n) * E n := by
      calc
        sig n * E n ≤ C * alpha n * beta n := hn_product
        _ = (C * beta n) * alpha n := by ring
        _ ≤ (C * beta n) * (2 * E n) :=
          mul_le_mul_of_nonneg_left hn_upper.1
            (mul_nonneg (le_of_lt hC) (hb n))
        _ = (2 * C * beta n) * E n := by ring
    by_contra h
    have hpos : 0 < (sig n - 2 * C * beta n) * E n :=
      mul_pos (sub_pos.mpr (lt_of_not_ge h)) (hE n)
    nlinarith only [hmul, hpos]
  have hEalpha : E n ≤ alpha n * (4 * C * c) := by
    calc
      E n ≤ (2 * c) * sig n := hEsig
      _ ≤ (2 * c) * (2 * C * alpha n) :=
        mul_le_mul_of_nonneg_left hsig_alpha
          (le_of_lt (mul_pos (by norm_num) hc))
      _ = alpha n * (4 * C * c) := by ring
  have hEbeta : E n ≤ beta n * (4 * C * c) := by
    calc
      E n ≤ (2 * c) * sig n := hEsig
      _ ≤ (2 * c) * (2 * C * beta n) :=
        mul_le_mul_of_nonneg_left hsig_beta
          (le_of_lt (mul_pos (by norm_num) hc))
      _ = beta n * (4 * C * c) := by ring
  refine ⟨?_, ?_, hn_upper.1, hn_upper.2⟩
  · calc
      (1 / (4 * C * c)) * E n = E n / (4 * C * c) := by ring
      _ ≤ alpha n := (div_le_iff₀ hK).mpr hEalpha
  · calc
      (1 / (4 * C * c)) * E n = E n / (4 * C * c) := by ring
      _ ≤ beta n := (div_le_iff₀ hK).mpr hEbeta

end PlanarPDE.AllPathSourceRobin
