import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RadialPower.SignedGreen

/-- Multiplication by one minus a cutoff kills the core and cannot increase
the actual essential supremum on its complement. -/
theorem cutoff_remainder_eLpNorm_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {A : Set X} (hA : MeasurableSet A)
    (f χ : X → ℝ) (hχ : ∀ᵐ x ∂μ, 0 ≤ χ x ∧ χ x ≤ 1)
    (hone : ∀ᵐ x ∂μ, x ∈ A → χ x = 1) :
    eLpNorm (fun x => (1-χ x)*f x) ∞ μ ≤ eLpNorm f ∞ (μ.restrict Aᶜ) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hA.compl]
  apply eLpNorm_mono_ae
  filter_upwards [hχ,hone] with x hx hx1
  by_cases hxA : x ∈ A
  · simp [hx1 hxA,hxA]
  · rw [indicator_of_mem (show x ∈ Aᶜ from hxA)]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr hx.2),Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hx.1])

theorem cutoff_remainder_memLp {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f χ : X → ℝ} (hf : MemLp f ∞ μ)
    (hχm : AEStronglyMeasurable χ μ)
    (hχ : ∀ᵐ x ∂μ, 0 ≤ χ x ∧ χ x ≤ 1) :
    MemLp (fun x => (1-χ x)*f x) ∞ μ := by
  apply hf.of_le ((aestronglyMeasurable_const.sub hχm).mul hf.aestronglyMeasurable)
  filter_upwards [hχ] with x hx
  change ‖(1-χ x)*f x‖ ≤ ‖f x‖
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr hx.2),Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hx.1])

/-- Genuine real essential-supremum decay transfers from the exterior to
the same cutoff remainder. Finiteness is retained before taking toReal. -/
theorem cutoff_remainder_linfty_tendsto {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {A : Set X} (hA : MeasurableSet A)
    (f : ℕ → X → ℝ) (hf : ∀ n, MemLp (f n) ∞ μ)
    (χ : X → ℝ) (hχ : ∀ᵐ x ∂μ, 0 ≤ χ x ∧ χ x ≤ 1)
    (hone : ∀ᵐ x ∂μ, x ∈ A → χ x = 1)
    (hsmall : Tendsto (fun n => (eLpNorm (f n) ∞ (μ.restrict Aᶜ)).toReal)
      atTop (𝓝 0)) :
    Tendsto (fun n => (eLpNorm (fun x => (1-χ x)*f n x) ∞ μ).toReal)
      atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) _ hsmall
  intro n
  apply ENNReal.toReal_mono (hf n |>.restrict Aᶜ |>.eLpNorm_ne_top)
  exact cutoff_remainder_eLpNorm_le μ hA (f n) χ hχ hone

end RadialPower.SignedGreen
