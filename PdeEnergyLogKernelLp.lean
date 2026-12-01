import PdeEnergyLogKernelMoment

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
namespace PlanarPDE

theorem translated_ball_integral {f : Plane → ℝ} {D : ℝ}
    (hf : IntegrableOn f (ball 0 D)) (x : Plane) :
    IntegrableOn (fun y => f (y-x)) (ball x D) ∧
      (∫ y in ball x D,f (y-x)) = ∫ y in ball (0 : Plane) D,f y := by
  let g := (ball (0 : Plane) D).indicator f
  have hg : Integrable g := (integrable_indicator_iff measurableSet_ball).mpr hf
  have he : (ball x D).indicator (fun y => f (y-x)) = fun y => g (y-x) := by
    ext y
    simp only [g,Set.indicator,mem_ball,dist_eq_norm,sub_zero]
  have hi : IntegrableOn (fun y => f (y-x)) (ball x D) := by
    apply (integrable_indicator_iff measurableSet_ball).mp
    rw [he]
    exact hg.comp_sub_right x
  refine ⟨hi,?_⟩
  rw [← integral_indicator measurableSet_ball,he,integral_sub_right_eq_self]
  exact integral_indicator measurableSet_ball

theorem logarithmic_ball_translated {D s : ℝ} (hD : 0 < D) (hs : 0 < s) (x : Plane) :
    IntegrableOn (fun y : Plane => (Real.log (D/‖x-y‖))^s) (ball x D) ∧
      (∫ y : Plane in ball x D,(Real.log (D/‖x-y‖))^s) ≤ s^s*(2*Real.pi*D^2) := by
  have h0 := logarithmic_disk_moment hD hs
  have ht := translated_ball_integral h0.1 x
  have he : (fun y : Plane => (Real.log (D/‖x-y‖))^s) =
      (fun y : Plane => (Real.log (D/‖y-x‖))^s) := by
    funext y
    rw [norm_sub_rev]
  rw [he]
  exact ⟨ht.1,ht.2.trans_le h0.2⟩

theorem logarithmic_kernel_nonneg {D : ℝ} (_hD : 0 < D) {x y : Plane}
    (hxy : ‖x-y‖ ≤ D) : 0 ≤ Real.log (D/‖x-y‖) := by
  by_cases he : x = y
  · simp [he]
  have hn : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  exact Real.log_nonneg ((le_div_iff₀ hn).mpr (by simpa using hxy))

/-- Uniform in the pole and every real exponent at least two. The same
constant depends only on the fixed containing radius. -/
theorem logarithmic_kernel_lp_bound {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set Plane) (x : Plane) (s : ℝ), 2 ≤ s →
      MeasurableSet Ω → Ω ⊆ ball x D →
      IntegrableOn (fun y => (Real.log (D/‖x-y‖))^s) Ω ∧
      (∫ y in Ω,(Real.log (D/‖x-y‖))^s)^(1/s) ≤ C*s := by
  let B := 2*Real.pi*D^2
  let C := max 1 B
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro Ω x s hs hΩm hΩ
  have hs0 : 0 < s := by linarith
  have hi := logarithmic_ball_translated hD hs0 x
  have hnon : ∀ y ∈ ball x D, 0 ≤ (Real.log (D/‖x-y‖))^s := by
    intro y hy
    apply Real.rpow_nonneg
    apply logarithmic_kernel_nonneg hD
    have hn : ‖x-y‖ < D := by simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using hy
    exact hn.le
  have hsub : (∫ y in Ω,(Real.log (D/‖x-y‖))^s) ≤ s^s*B := by
    apply le_trans (setIntegral_mono_set hi.1
      (ae_restrict_of_forall_mem measurableSet_ball hnon)
      (Eventually.of_forall hΩ)) hi.2
  refine ⟨hi.1.mono_set hΩ,?_⟩
  have hleft : 0 ≤ ∫ y in Ω,(Real.log (D/‖x-y‖))^s :=
    setIntegral_nonneg hΩm fun y hy => hnon y (hΩ hy)
  have hroot : B^(1/s) ≤ C := by
    calc
      _ ≤ C^(1/s) := Real.rpow_le_rpow hB (le_max_right _ _) (by positivity)
      _ ≤ C := Real.rpow_le_self_of_one_le (le_max_left _ _)
        ((div_le_one hs0).mpr (by linarith))
  calc
    _ ≤ (s^s*B)^(1/s) := Real.rpow_le_rpow hleft hsub (by positivity)
    _ = s*B^(1/s) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hs0.le s) hB,← Real.rpow_mul hs0.le]
      rw [mul_one_div_cancel hs0.ne',Real.rpow_one]
    _ ≤ s*C := mul_le_mul_of_nonneg_left hroot hs0.le
    _ = C*s := mul_comm _ _

end PlanarPDE
