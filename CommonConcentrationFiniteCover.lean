import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace PlanarPDE.CommonConcentration

theorem finite_cover_lpNorm_le
    {X : Type*} [MeasurableSpace X] (mu : Measure X)
    {I : Type*} [Fintype I] {Omega : Set X} (_hOmega : MeasurableSet Omega)
    (A : I → Set X) (_hA : ∀ i, MeasurableSet (A i))
    (hsub : ∀ i, A i ⊆ Omega) (hcover : Omega ⊆ ⋃ i, A i)
    {u : X → ℝ} {s B : ℝ} (hs : 0 < s) (hB : 0 ≤ B)
    (hu : MemLp u (ENNReal.ofReal s) (mu.restrict Omega))
    (hlocal : ∀ i, lpNorm u (ENNReal.ofReal s) (mu.restrict (A i)) ≤ B) :
    lpNorm u (ENNReal.ofReal s) (mu.restrict Omega) ≤
      (Fintype.card I : ℝ) ^ (1 / s) * B := by
  have hp0 : ENNReal.ofReal s ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr hs)
  have hptop : ENNReal.ofReal s ≠ ∞ := ENNReal.ofReal_ne_top
  have hrs : (1 / s) * s = 1 := by
    field_simp
  have hsr : s * (1 / s) = 1 := by
    field_simp
  have hroot : 0 ≤ 1 / s := by positivity
  have hnorm (nu : Measure X) :
      eLpNorm u (ENNReal.ofReal s) nu =
        (∫⁻ x, ‖u x‖ₑ ^ s ∂nu) ^ (1 / s) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop]
    simp only [ENNReal.toReal_ofReal hs.le]
  have hlocal_integral (i : I) :
      (∫⁻ x in A i, ‖u x‖ₑ ^ s ∂mu) ≤ (ENNReal.ofReal B) ^ s := by
    have hui : MemLp u (ENNReal.ofReal s) (mu.restrict (A i)) :=
      hu.mono_measure (Measure.restrict_mono (hsub i) le_rfl)
    have hei :
        eLpNorm u (ENNReal.ofReal s) (mu.restrict (A i)) =
          ENNReal.ofReal
            (lpNorm u (ENNReal.ofReal s) (mu.restrict (A i))) := by
      rw [← toReal_eLpNorm hui.aestronglyMeasurable,
        ENNReal.ofReal_toReal hui.eLpNorm_ne_top]
    have hi :
        eLpNorm u (ENNReal.ofReal s) (mu.restrict (A i)) ≤
          ENNReal.ofReal B := by
      rw [hei]
      exact ENNReal.ofReal_le_ofReal (hlocal i)
    have hi_pow := ENNReal.rpow_le_rpow hi hs.le
    rw [hnorm, ← ENNReal.rpow_mul, hrs, ENNReal.rpow_one] at hi_pow
    exact hi_pow
  have hintegral :
      (∫⁻ x in Omega, ‖u x‖ₑ ^ s ∂mu) ≤
        (Fintype.card I : ℝ≥0∞) * (ENNReal.ofReal B) ^ s := by
    calc
      (∫⁻ x in Omega, ‖u x‖ₑ ^ s ∂mu) ≤
          ∫⁻ x in ⋃ i, A i, ‖u x‖ₑ ^ s ∂mu :=
        lintegral_mono_set hcover
      _ ≤ ∑' i, ∫⁻ x in A i, ‖u x‖ₑ ^ s ∂mu :=
        lintegral_iUnion_le A (fun x => ‖u x‖ₑ ^ s)
      _ = ∑ i, ∫⁻ x in A i, ‖u x‖ₑ ^ s ∂mu := tsum_fintype _
      _ ≤ ∑ _i : I, (ENNReal.ofReal B) ^ s :=
        Finset.sum_le_sum (fun i _ => hlocal_integral i)
      _ = (Fintype.card I : ℝ≥0∞) * (ENNReal.ofReal B) ^ s := by
        simp [nsmul_eq_mul]
  have henorm :
      eLpNorm u (ENNReal.ofReal s) (mu.restrict Omega) ≤
        (Fintype.card I : ℝ≥0∞) ^ (1 / s) * ENNReal.ofReal B := by
    rw [hnorm]
    calc
      (∫⁻ x in Omega, ‖u x‖ₑ ^ s ∂mu) ^ (1 / s) ≤
          ((Fintype.card I : ℝ≥0∞) * (ENNReal.ofReal B) ^ s) ^
            (1 / s) :=
        ENNReal.rpow_le_rpow hintegral hroot
      _ = (Fintype.card I : ℝ≥0∞) ^ (1 / s) * ENNReal.ofReal B := by
        rw [ENNReal.mul_rpow_of_nonneg]
        · rw [← ENNReal.rpow_mul, hsr, ENNReal.rpow_one]
        · exact hroot
  have hfinite :
      (Fintype.card I : ℝ≥0∞) ^ (1 / s) * ENNReal.ofReal B ≠ ∞ := by
    finiteness
  have hreal := ENNReal.toReal_mono hfinite henorm
  rw [toReal_eLpNorm hu.aestronglyMeasurable] at hreal
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hB] at hreal
  simpa using hreal

end PlanarPDE.CommonConcentration
