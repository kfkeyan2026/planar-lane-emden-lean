import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace PlanarPDE.LeastEnergy

theorem higher_lp_uniform_bounded_approximation
    {X : Type*} [MeasurableSpace X] (mu : Measure X) [IsFiniteMeasure mu]
    {a b : Real} (ha : 1 <= a) (hab : a < b) {eps : Real} (heps : 0 < eps) :
    exists M : Real, 0 < M /\ forall f : X -> Real,
      StronglyMeasurable f -> MemLp f (ENNReal.ofReal b) mu ->
      eLpNorm f (ENNReal.ofReal b) mu <= 1 ->
      exists g : X -> Real, StronglyMeasurable g /\
        (forall x, abs (g x) <= M) /\
        MemLp g (∞ : ℝ≥0∞) mu /\
        eLpNorm (fun x => f x-g x) (ENNReal.ofReal a) mu <= ENNReal.ofReal eps := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb_pos : 0 < b := lt_trans ha_pos hab
  have heps_pow : 0 < eps ^ a := Real.rpow_pos_of_pos heps a
  have hsmall : ∀ᶠ m : Real in atTop, m ^ (a - b) < eps ^ a := by
    simpa only [neg_sub] using
      (_root_.tendsto_rpow_neg_atTop (sub_pos.mpr hab)).eventually
        (eventually_lt_nhds heps_pow)
  obtain ⟨M, hM, hMsmall⟩ :=
    ((eventually_gt_atTop (0 : Real)).and hsmall).exists
  refine ⟨M, hM, ?_⟩
  intro f hf _ hunit
  let s : Set X := {x | abs (f x) <= M}
  have hs : MeasurableSet s :=
    measurableSet_le hf.measurable.abs measurable_const
  let g : X → Real := s.indicator f
  have hg : StronglyMeasurable g := hf.indicator hs
  have hg_bound : ∀ x, abs (g x) <= M := by
    intro x
    by_cases hx : x ∈ s
    · have hfx : abs (f x) <= M := hx
      simpa only [g, Set.indicator_of_mem hx] using hfx
    · simp only [g, Set.indicator_of_notMem hx, abs_zero]
      exact hM.le
  have hg_mem : MemLp g (∞ : ℝ≥0∞) mu :=
    MemLp.of_bound hg.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using hg_bound x)
  refine ⟨g, hg, hg_bound, hg_mem, ?_⟩
  have hpoint : ∀ x, ‖f x - g x‖ ^ a <= M ^ (a - b) * ‖f x‖ ^ b := by
    intro x
    by_cases hx : x ∈ s
    · simp only [g, Set.indicator_of_mem hx, sub_self, norm_zero,
        Real.zero_rpow ha_pos.ne']
      exact mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg (norm_nonneg _) _)
    · have htail : M < ‖f x‖ := by
        have hnot : ¬ abs (f x) <= M := hx
        simpa only [not_le, Real.norm_eq_abs] using hnot
      have hfx : 0 < ‖f x‖ := lt_trans hM htail
      have hp : M ^ (b - a) <= ‖f x‖ ^ (b - a) :=
        Real.rpow_le_rpow hM.le htail.le (sub_pos.mpr hab).le
      have hmul : ‖f x‖ ^ a * M ^ (b - a) <= ‖f x‖ ^ b := by
        calc
          ‖f x‖ ^ a * M ^ (b - a) <=
              ‖f x‖ ^ a * ‖f x‖ ^ (b - a) :=
            mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg (norm_nonneg _) _)
          _ = ‖f x‖ ^ b := by
            rw [← Real.rpow_add hfx]
            congr 1
            ring
      have hcancel : M ^ (a - b) * M ^ (b - a) = 1 := by
        rw [← Real.rpow_add hM]
        simp
      simp only [g, Set.indicator_of_notMem hx, sub_zero]
      calc
        ‖f x‖ ^ a = M ^ (a - b) * (‖f x‖ ^ a * M ^ (b - a)) := by
          calc
            ‖f x‖ ^ a = ‖f x‖ ^ a * 1 := (mul_one _).symm
            _ = ‖f x‖ ^ a * (M ^ (a - b) * M ^ (b - a)) := by
              rw [hcancel]
            _ = _ := by ring
        _ <= M ^ (a - b) * ‖f x‖ ^ b :=
          mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hM.le _)
  have hIb : (∫⁻ x, ‖f x‖ₑ ^ b ∂mu) <= 1 := by
    have hroot : (∫⁻ x, ‖f x‖ₑ ^ b ∂mu) ^ (1 / b) <= 1 := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
        (p := ENNReal.ofReal b) (by positivity) (by simp),
        ENNReal.toReal_ofReal hb_pos.le] at hunit
      exact hunit
    have hp := ENNReal.rpow_le_rpow hroot hb_pos.le
    simpa only [← ENNReal.rpow_mul, one_div_mul_cancel hb_pos.ne',
      ENNReal.rpow_one, ENNReal.one_rpow] using hp
  have hIa : (∫⁻ x, ‖f x - g x‖ₑ ^ a ∂mu) <= ENNReal.ofReal (eps ^ a) := by
    calc
      (∫⁻ x, ‖f x - g x‖ₑ ^ a ∂mu) <=
          ∫⁻ x, ENNReal.ofReal (M ^ (a - b)) * ‖f x‖ₑ ^ b ∂mu := by
        apply lintegral_mono
        intro x
        have hpointE := ENNReal.ofReal_le_ofReal (hpoint x)
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _)] at hpointE
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ha_pos.le,
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hb_pos.le] at hpointE
        simpa only [ofReal_norm] using hpointE
      _ = ENNReal.ofReal (M ^ (a - b)) * (∫⁻ x, ‖f x‖ₑ ^ b ∂mu) := by
        rw [lintegral_const_mul _ (hf.measurable.enorm.pow_const b)]
      _ <= ENNReal.ofReal (M ^ (a - b)) * 1 := by
        gcongr
      _ <= ENNReal.ofReal (eps ^ a) := by
        simpa only [mul_one] using ENNReal.ofReal_le_ofReal hMsmall.le
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
    (p := ENNReal.ofReal a) (by positivity) (by simp),
    ENNReal.toReal_ofReal ha_pos.le]
  calc
    (∫⁻ x, ‖f x - g x‖ₑ ^ a ∂mu) ^ (1 / a) <=
        (ENNReal.ofReal (eps ^ a)) ^ (1 / a) :=
      ENNReal.rpow_le_rpow hIa (one_div_pos.mpr ha_pos).le
    _ = ENNReal.ofReal eps := by
      rw [← ENNReal.ofReal_rpow_of_nonneg heps.le ha_pos.le,
        ← ENNReal.rpow_mul, mul_one_div_cancel ha_pos.ne', ENNReal.rpow_one]

end PlanarPDE.LeastEnergy
