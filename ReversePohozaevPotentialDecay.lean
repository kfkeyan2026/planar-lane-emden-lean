import ReversePohozaevPotentialUpper
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology

namespace RadialPower.ReversePohozaev

/-- Every coefficient strictly below the normalized total mass gives an
eventual logarithmic upper bound for the renormalized potential. -/
theorem renormalizedLogPotential_decay_of_bounded
    {f : ℂ → ℝ}
    (hfc : Continuous f)
    (hfi : Integrable f)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hf_nonneg : ∀ y, 0 ≤ f y)
    (hf_le : ∀ y, f y ≤ M)
    {b : ℝ}
    (hb : b < (∫ y : ℂ, f y) / (2 * Real.pi)) :
    ∃ C R : ℝ, 0 < R ∧
      ∀ x : ℂ, R ≤ ‖x‖ →
        renormalizedLogPotential f x ≤
          C - b * Real.log (1 + ‖x‖) := by
  let A : ℝ := ∫ y : ℂ, f y
  let I : ℝ → ℝ :=
    fun r => ∫ y in Metric.closedBall (0 : ℂ) r, f y
  have hc :
      AECover volume atTop
        (fun r : ℝ => Metric.closedBall (0 : ℂ) r) :=
    aecover_closedBall tendsto_id
  have ht := hc.integral_tendsto_of_countably_generated hfi
  have htI : Tendsto I atTop (𝓝 A) := by
    simpa only [I, A] using ht
  have htq :
      Tendsto (fun r : ℝ => (2 * I r - A) / (2 * Real.pi))
        atTop (𝓝 (A / (2 * Real.pi))) := by
    have htcalc :
        Tendsto (fun r : ℝ => (2 * I r - A) / (2 * Real.pi))
          atTop (𝓝 ((2 * A - A) / (2 * Real.pi))) := by
      simpa only [Function.comp_def] using
        ((htI.const_mul 2).sub
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => A) atTop (𝓝 A))).div_const
          (2 * Real.pi)
    have hAeq : 2 * A - A = A := by ring
    simpa only [hAeq] using htcalc
  have hbA : b < A / (2 * Real.pi) := hb
  have hevent :
      ∀ᶠ r : ℝ in atTop, b < (2 * I r - A) / (2 * Real.pi) :=
    htq.eventually (eventually_gt_nhds hbA)
  obtain ⟨r, hr⟩ := eventually_atTop.mp hevent
  let R₀ : ℝ := max r 0
  have hR₀ : 0 ≤ R₀ := le_max_right r 0
  have hcoef : b < (2 * I R₀ - A) / (2 * Real.pi) :=
    hr R₀ (le_max_left r 0)
  let C : ℝ :=
    (I R₀ * Real.log (4 * (1 + R₀)) +
      (A - I R₀) * Real.log 2 +
      M * (∫ z : ℂ, negativeLogKernel z)) / (2 * Real.pi)
  refine ⟨C, 2 * (R₀ + 1), by positivity, ?_⟩
  intro x hx
  have hupper :=
    renormalizedLogPotential_upper_of_bounded
      hfc hfi hM hf_nonneg hf_le hR₀ x hx
  change
    renormalizedLogPotential f x ≤
      -(2 * I R₀ - A) / (2 * Real.pi) *
        Real.log (1 + ‖x‖) + C at hupper
  have hlog : 0 ≤ Real.log (1 + ‖x‖) :=
    Real.log_nonneg (by nlinarith [norm_nonneg x])
  have hmul :=
    mul_le_mul_of_nonneg_right (le_of_lt hcoef) hlog
  have hneg :
      -(2 * I R₀ - A) / (2 * Real.pi) =
        -((2 * I R₀ - A) / (2 * Real.pi)) := by
    ring
  rw [hneg] at hupper
  dsimp only [C] at *
  nlinarith

/-- A continuous real representation by the renormalized potential gives
a global power upper bound for the exponential of the represented function. -/
theorem exp_decay_of_renormalizedLogPotential_representation
    {f : ℂ → ℝ}
    (hfc : Continuous f)
    (hfi : Integrable f)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hf_nonneg : ∀ y, 0 ≤ f y)
    (hf_le : ∀ y, f y ≤ M)
    {u : ℂ → ℝ}
    (huc : Continuous u)
    (c : ℝ)
    (hrepresentation :
      ∀ x : ℂ, u x = c + renormalizedLogPotential f x)
    {b : ℝ}
    (hb : b < (∫ y : ℂ, f y) / (2 * Real.pi)) :
    ∃ A : ℝ, 0 < A ∧
      ∀ x : ℂ, Real.exp (u x) ≤ A / (1 + ‖x‖) ^ b := by
  obtain ⟨C, R, hR, hupper⟩ :=
    renormalizedLogPotential_decay_of_bounded
      hfc hfi hM hf_nonneg hf_le hb
  let g : ℂ → ℝ :=
    fun x => Real.exp (u x + b * Real.log (1 + ‖x‖))
  have hbase : ∀ x : ℂ, 0 < 1 + ‖x‖ := by
    intro x
    positivity
  have hlogc : Continuous (fun x : ℂ => Real.log (1 + ‖x‖)) :=
    (continuous_const.add continuous_norm).log
      (fun x => ne_of_gt (hbase x))
  have hgc : Continuous g := by
    simpa only [g, Function.comp_def, Pi.add_apply, Pi.mul_apply] using
      Real.continuous_exp.comp
        (huc.add (continuous_const.mul hlogc))
  have hcompact :
      IsCompact (g '' Metric.closedBall (0 : ℂ) R) :=
    (isCompact_closedBall (0 : ℂ) R).image hgc
  obtain ⟨A₀, hA₀⟩ := hcompact.bddAbove
  let A : ℝ := max A₀ (Real.exp (c + C)) + 1
  have hA : 0 < A := by
    have hmax : Real.exp (c + C) ≤ max A₀ (Real.exp (c + C)) :=
      le_max_right _ _
    have hexp : 0 < Real.exp (c + C) := Real.exp_pos _
    dsimp only [A]
    linarith
  have hg_bound : ∀ x : ℂ, g x ≤ A := by
    intro x
    by_cases hx : R ≤ ‖x‖
    · have hu :
          u x + b * Real.log (1 + ‖x‖) ≤ c + C := by
        rw [hrepresentation x]
        have hp := hupper x hx
        linarith
      have hgexp : g x ≤ Real.exp (c + C) :=
        Real.exp_le_exp.mpr hu
      have hmax :
          Real.exp (c + C) ≤ max A₀ (Real.exp (c + C)) :=
        le_max_right _ _
      dsimp only [A]
      linarith
    · have hxball : x ∈ Metric.closedBall (0 : ℂ) R := by
        simp only [Metric.mem_closedBall, dist_zero_right]
        exact le_of_lt (lt_of_not_ge hx)
      have hgA₀ : g x ≤ A₀ :=
        hA₀ (Set.mem_image_of_mem g hxball)
      have hmax : A₀ ≤ max A₀ (Real.exp (c + C)) :=
        le_max_left _ _
      dsimp only [A]
      linarith
  refine ⟨A, hA, ?_⟩
  intro x
  have hpow : 0 < (1 + ‖x‖) ^ b :=
    Real.rpow_pos_of_pos (hbase x) b
  apply (le_div_iff₀ hpow).mpr
  have hidentity :
      Real.exp (u x) * (1 + ‖x‖) ^ b = g x := by
    rw [Real.rpow_def_of_pos (hbase x), ← Real.exp_add]
    dsimp only [g]
    congr 1
    ring
  rw [hidentity]
  exact hg_bound x

end RadialPower.ReversePohozaev
