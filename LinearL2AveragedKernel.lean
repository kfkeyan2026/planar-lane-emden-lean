import Mathlib

open MeasureTheory
open scoped ENNReal

namespace RadialPower.ProjectedLinear

variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
variable {nu : Measure A} [IsFiniteMeasure nu]
variable {mu : Measure X} [SFinite mu]

theorem kernel_slice_integrable
    (k : A → X → ℂ)
    (hk : Measurable (Function.uncurry k))
    (C : ℝ)
    (hbound : ∀ a x, ‖k a x‖ ≤ C)
    (x : X) :
    Integrable (fun a => k a x) nu := by
  apply Integrable.of_bound
    ((hk.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) C
  exact Filter.Eventually.of_forall fun a => hbound a x

theorem averaged_kernel_norm_le
    (k : A → X → ℂ)
    (hk : Measurable (Function.uncurry k))
    (C : ℝ)
    (hbound : ∀ a x, ‖k a x‖ ≤ C)
    (x : X) :
    ‖∫ a, k a x ∂nu‖ ≤ C * nu.real Set.univ := by
  have hs := kernel_slice_integrable (nu := nu) k hk C hbound x
  calc
    ‖∫ a, k a x ∂nu‖ ≤ ∫ a, ‖k a x‖ ∂nu :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _a : A, C ∂nu :=
      integral_mono_ae hs.norm (integrable_const C)
        (Filter.Eventually.of_forall fun a => hbound a x)
    _ = C * nu.real Set.univ := by
      simp [mul_comm]

omit [SFinite mu] in
theorem averaged_multiplier_memLp
    (F : Lp ℂ 2 mu)
    (k : A → X → ℂ)
    (hk : Measurable (Function.uncurry k))
    (C : ℝ)
    (hbound : ∀ a x, ‖k a x‖ ≤ C) :
    MemLp (fun x => (∫ a, k a x ∂nu) * F x) 2 mu := by
  have hm :
      AEStronglyMeasurable (fun x => ∫ a, k a x ∂nu) mu := by
    exact
      (hk.comp measurable_swap).aestronglyMeasurable.integral_prod_right'
  apply (Lp.memLp F).of_le_mul
    (c := C * nu.real Set.univ) (hm.mul (Lp.aestronglyMeasurable F))
  exact Filter.Eventually.of_forall fun x => by
    dsimp only [Pi.mul_apply]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (averaged_kernel_norm_le (nu := nu) k hk C hbound x)
      (norm_nonneg (F x))

theorem integral_eq_averaged_multiplier
    (F : Lp ℂ 2 mu)
    (U : A → Lp ℂ 2 mu)
    (hU : Integrable U nu)
    (k : A → X → ℂ)
    (hk : Measurable (Function.uncurry k))
    (C : ℝ)
    (hC : 0 ≤ C)
    (hbound : ∀ a x, ‖k a x‖ ≤ C)
    (hrep : ∀ a, (U a : X → ℂ) =ᵐ[mu] fun x => k a x * F x) :
    (((∫ a, U a ∂nu) : Lp ℂ 2 mu) : X → ℂ) =ᵐ[mu]
      fun x => (∫ a, k a x ∂nu) * F x := by
  let r : X → ℂ := fun x => (∫ a, k a x ∂nu) * F x
  have hr : MemLp r 2 mu :=
    averaged_multiplier_memLp (nu := nu) F k hk C hbound
  let V : Lp ℂ 2 mu := hr.toLp r
  have hV : (V : X → ℂ) =ᵐ[mu] r := hr.coeFn_toLp
  have heq : (∫ a, U a ∂nu) = V := by
    apply ext_inner_left ℂ
    intro G
    have hGF :
        Integrable (fun x : X => inner ℂ (G x) (F x)) mu :=
      L2.integrable_inner G F
    have hp :
        Integrable
          (Function.uncurry
            (fun a x => k a x * inner ℂ (G x) (F x)))
          (nu.prod mu) := by
      have hd :
          Integrable
            (fun z : A × X => C * ‖inner ℂ (G z.2) (F z.2)‖)
            (nu.prod mu) :=
        (integrable_const C).mul_prod hGF.norm
      apply hd.mono'
        (hk.aestronglyMeasurable.mul hGF.aestronglyMeasurable.comp_snd)
      exact Filter.Eventually.of_forall fun z => by
        change ‖k z.1 z.2 * inner ℂ (G z.2) (F z.2)‖ ≤
          C * ‖inner ℂ (G z.2) (F z.2)‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (le_trans (hbound z.1 z.2) (le_max_left C 0))
          (norm_nonneg _) |>.trans (by rw [max_eq_left hC])
    have hpair (a : A) :
        inner ℂ G (U a) =
          ∫ x, k a x * inner ℂ (G x) (F x) ∂mu := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hrep a] with x hx
      rw [hx]
      change inner ℂ (G x) ((k a x) • F x) =
        k a x * inner ℂ (G x) (F x)
      rw [inner_smul_right]
    calc
      inner ℂ G (∫ a, U a ∂nu) =
          ∫ a, inner ℂ G (U a) ∂nu := (integral_inner hU G).symm
      _ = ∫ a, ∫ x, k a x * inner ℂ (G x) (F x) ∂mu ∂nu := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hpair
      _ = ∫ x, ∫ a, k a x * inner ℂ (G x) (F x) ∂nu ∂mu :=
        integral_integral_swap hp
      _ = ∫ x, (∫ a, k a x ∂nu) * inner ℂ (G x) (F x) ∂mu := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x =>
          integral_mul_const (inner ℂ (G x) (F x)) _
      _ = inner ℂ G V := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hV] with x hx
        rw [hx]
        change
          (∫ a, k a x ∂nu) * inner ℂ (G x) (F x) =
            inner ℂ (G x) ((∫ a, k a x ∂nu) • F x)
        rw [inner_smul_right]
  rw [heq]
  exact hV

end RadialPower.ProjectedLinear
