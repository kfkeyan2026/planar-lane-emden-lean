import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace PlanarPDE.GreenQuotient

theorem young_pointwise_lintegral
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    {r h s : ℝ} (hr : 0 < r) (hh : 0 < h) (hs : 1 < s)
    (hrs : r < s) (hhs : h < s)
    (hexp : 1 + 1 / s = 1 / r + 1 / h) :
    (∫⁻ y, f y * g y ∂μ) ^ s ≤
      (∫⁻ y, (f y) ^ r * (g y) ^ h ∂μ) *
        (∫⁻ y, (f y) ^ r ∂μ) ^ (s / r - 1) *
        (∫⁻ y, (g y) ^ h ∂μ) ^ (s / h - 1) := by
  classical
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  let a : ℝ := 1 / s
  let b : ℝ := 1 / r - 1 / s
  let c : ℝ := 1 / h - 1 / s
  have ha : 0 ≤ a := le_of_lt (one_div_pos.mpr hs0)
  have hb : 0 ≤ b := by
    dsimp [b]
    apply sub_nonneg.mpr
    apply (div_le_div_iff₀ hs0 hr).2
    simpa using hrs.le
  have hc : 0 ≤ c := by
    dsimp [c]
    apply sub_nonneg.mpr
    apply (div_le_div_iff₀ hs0 hh).2
    simpa using hhs.le
  have habc : a + (b + c) = 1 := by
    dsimp [a, b, c]
    linarith [hexp]
  have her : r * a + r * b = 1 := by
    dsimp [a, b]
    field_simp
    ring
  have heh : h * a + h * c = 1 := by
    dsimp [a, c]
    field_simp
    ring
  have hfactor (y : X) :
      ((f y) ^ r * (g y) ^ h) ^ a *
          ((f y) ^ r) ^ b * ((g y) ^ h) ^ c =
        f y * g y := by
    calc
      ((f y) ^ r * (g y) ^ h) ^ a *
            ((f y) ^ r) ^ b * ((g y) ^ h) ^ c =
          ((f y) ^ (r * a) * (f y) ^ (r * b)) *
            ((g y) ^ (h * a) * (g y) ^ (h * c)) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ ha]
              simp only [← ENNReal.rpow_mul]
              ac_rfl
      _ = (f y) ^ (r * a + r * b) *
            (g y) ^ (h * a + h * c) := by
              rw [← ENNReal.rpow_add_of_nonneg _ _
                (mul_nonneg hr.le ha) (mul_nonneg hr.le hb)]
              rw [← ENNReal.rpow_add_of_nonneg _ _
                (mul_nonneg hh.le ha) (mul_nonneg hh.le hc)]
      _ = f y * g y := by simp [her, heh]
  let F : Fin 3 → X → ℝ≥0∞ :=
    ![fun y => (f y) ^ r * (g y) ^ h,
      fun y => (f y) ^ r,
      fun y => (g y) ^ h]
  let p : Fin 3 → ℝ := ![a, b, c]
  have hF : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      AEMeasurable (F i) μ := by
    intro i _
    fin_cases i
    · simpa [F, Pi.mul_def] using (hf.pow_const r).mul (hg.pow_const h)
    · simpa [F] using hf.pow_const r
    · simpa [F] using hg.pow_const h
  have hp : ∑ i ∈ (Finset.univ : Finset (Fin 3)), p i = 1 := by
    simpa [p, Fin.sum_univ_succ] using habc
  have hp0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ p i := by
    intro i _
    fin_cases i
    · simpa [p] using ha
    · simpa [p] using hb
    · simpa [p] using hc
  have hholder :
      (∫⁻ y, ((f y) ^ r * (g y) ^ h) ^ a *
          ((f y) ^ r) ^ b * ((g y) ^ h) ^ c ∂μ) ≤
        (∫⁻ y, (f y) ^ r * (g y) ^ h ∂μ) ^ a *
          (∫⁻ y, (f y) ^ r ∂μ) ^ b *
          (∫⁻ y, (g y) ^ h ∂μ) ^ c := by
    simpa [F, p, Fin.prod_univ_succ, ← mul_assoc] using
      (ENNReal.lintegral_prod_norm_pow_le
        (Finset.univ : Finset (Fin 3)) hF hp hp0)
  have hholder' :
      (∫⁻ y, f y * g y ∂μ) ≤
        (∫⁻ y, (f y) ^ r * (g y) ^ h ∂μ) ^ a *
          (∫⁻ y, (f y) ^ r ∂μ) ^ b *
          (∫⁻ y, (g y) ^ h ∂μ) ^ c := by
    simpa only [hfactor] using hholder
  have has : a * s = 1 := by
    dsimp [a]
    field_simp
  have hbs : b * s = s / r - 1 := by
    dsimp [b]
    field_simp
  have hcs : c * s = s / h - 1 := by
    dsimp [c]
    field_simp
  have hraised := ENNReal.rpow_le_rpow hholder' hs0.le
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ hs0.le,
    ← ENNReal.rpow_mul, has, hbs, hcs, ENNReal.rpow_one] using hraised

end PlanarPDE.GreenQuotient
