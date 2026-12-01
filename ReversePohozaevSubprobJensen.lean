import Mathlib

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set MeasureTheory
open scoped Topology

namespace RadialPower.ReversePohozaev

theorem exp_integral_le_one_add_integral_exp
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (hm : μ.real univ ≤ 1) {g : α → ℝ}
    (hg : Integrable g μ) (he : Integrable (fun x => Real.exp (g x)) μ) :
    Real.exp (∫ x, g x ∂μ) ≤ 1 + ∫ x, Real.exp (g x) ∂μ := by
  by_cases hμ : μ = 0
  · subst μ
    simp
  let : NeZero μ := ⟨hμ⟩
  let m : ℝ := μ.real univ
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hm1 : m ≤ 1 := hm
  have hmass (f : α → ℝ) :
      m * (⨍ x, f x ∂μ) = ∫ x, f x ∂μ := by
    simpa only [m, smul_eq_mul] using measure_smul_average μ f
  have hj :
      Real.exp (⨍ x, g x ∂μ) ≤ ⨍ x, Real.exp (g x) ∂μ :=
    convexOn_exp.map_average_le
      Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all μ (fun x => mem_univ (g x))) hg he
  have hc := convexOn_exp.2
    (mem_univ (⨍ x, g x ∂μ)) (mem_univ (0 : ℝ))
    hm0 (sub_nonneg.mpr hm1) (by ring : m + (1 - m) = 1)
  have hc' :
      Real.exp (m * (⨍ x, g x ∂μ)) ≤
        m * Real.exp (⨍ x, g x ∂μ) + (1 - m) := by
    simpa only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] using hc
  calc
    Real.exp (∫ x, g x ∂μ) =
        Real.exp (m * (⨍ x, g x ∂μ)) := by rw [hmass g]
    _ ≤ m * Real.exp (⨍ x, g x ∂μ) + (1 - m) := hc'
    _ ≤ m * (⨍ x, Real.exp (g x) ∂μ) + (1 - m) :=
      add_le_add (mul_le_mul_of_nonneg_left hj hm0) le_rfl
    _ = (∫ x, Real.exp (g x) ∂μ) + (1 - m) := by
      rw [hmass (fun x => Real.exp (g x))]
    _ ≤ 1 + ∫ x, Real.exp (g x) ∂μ := by linarith

end RadialPower.ReversePohozaev
