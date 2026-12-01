import LinearPhysicalGramRescaling

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace RadialPower.LinearInverse

theorem signed_blowup_core_integral_tendsto
    {S : Set GramPlane} (hS : MeasurableSet S)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (ξ : ℕ → GramPlane)
    {f : ℕ → GramPlane → ℝ}
    (hf : ∀ᶠ n in atTop, ContinuousOn (f n) S)
    (hmem : ∀ y : GramPlane, ∀ᶠ n in atTop, ξ n + δ n • y ∈ S)
    {F H : GramPlane → ℝ} (hH : Integrable H)
    (hbound : ∀ᶠ n in atTop, ∀ y : GramPlane,
      |(δ n)^2 * S.indicator (f n) (ξ n + δ n • y)| ≤ H y)
    (hlim : ∀ y : GramPlane,
      Tendsto (fun n => (δ n)^2 * f n (ξ n + δ n • y)) atTop (𝓝 (F y))) :
    Tendsto (fun n => ∫ x in S, f n x) atTop (𝓝 (∫ y : GramPlane, F y)) := by
  classical
  let G : ℕ → GramPlane → ℝ :=
    fun n y => (δ n)^2 * S.indicator (f n) (ξ n + δ n • y)

  have hG_meas :
      ∀ᶠ n in atTop, AEStronglyMeasurable (G n) := by
    filter_upwards [hf] with n hn
    have hind : Measurable (S.indicator (f n)) := by
      exact hn.measurable_piecewise continuousOn_const hS
    have haff : Continuous (fun y : GramPlane => ξ n + δ n • y) :=
      continuous_const.add (continuous_id.const_smul (δ n))
    have hmeas : Measurable (G n) :=
      measurable_const.mul (hind.comp haff.measurable)
    exact hmeas.aestronglyMeasurable

  have hG_bound :
      ∀ᶠ n in atTop, ∀ᵐ y : GramPlane, ‖G n y‖ ≤ H y := by
    filter_upwards [hbound] with n hn
    exact Filter.Eventually.of_forall fun y => by
      simpa only [G, Real.norm_eq_abs] using hn y

  have hG_lim :
      ∀ᵐ y : GramPlane,
        Tendsto (fun n => G n y) atTop (𝓝 (F y)) := by
    apply Filter.Eventually.of_forall
    intro y
    apply (hlim y).congr'
    filter_upwards [hmem y] with n hn
    simp only [G, Set.indicator_of_mem hn]

  have hconv :
      Tendsto (fun n => ∫ y : GramPlane, G n y)
        atTop (𝓝 (∫ y : GramPlane, F y)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      H hG_meas hG_bound hH hG_lim

  have hEq (n : ℕ) :
      (∫ x in S, f n x) = ∫ y : GramPlane, G n y := by
    calc
      (∫ x in S, f n x) =
          ∫ x : GramPlane, S.indicator (f n) x := by
            rw [integral_indicator hS]
      _ = (δ n)^2 *
          (∫ y : GramPlane, S.indicator (f n) (ξ n + δ n • y)) :=
        plane_integral_affine_scale (S.indicator (f n)) (hδ n) (ξ n)
      _ = ∫ y : GramPlane, G n y := by
        dsimp only [G]
        rw [integral_const_mul]

  exact hconv.congr' (Filter.Eventually.of_forall fun n => (hEq n).symm)

end RadialPower.LinearInverse
