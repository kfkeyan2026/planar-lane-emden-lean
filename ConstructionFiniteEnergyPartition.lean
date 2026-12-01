import Mathlib

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal

namespace RadialPower.ReducedEquations

theorem finite_moving_core_integral_tendsto
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {N : ℕ}
    {Ω : Set X} (_hΩ : MeasurableSet Ω) (hfinite : μ Ω < ∞)
    (S : ℕ → Fin N → Set X) (hS : ∀ n i, MeasurableSet (S n i))
    (hsub : ∀ n i, S n i ⊆ Ω)
    (hdisj : ∀ n, Pairwise (fun i j => Disjoint (S n i) (S n j)))
    {f : ℕ → X → ℝ} (hf : ∀ᶠ n in atTop, IntegrableOn (f n) Ω μ)
    {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hb0 : Tendsto b atTop (𝓝 0))
    (hsmall : ∀ᶠ n in atTop, ∀ x ∈ Ω \ (⋃ i, S n i), |f n x| ≤ b n)
    {L : Fin N → ℝ}
    (hcore : ∀ i, Tendsto (fun n => ∫ x in S n i, f n x ∂μ) atTop (𝓝 (L i))) :
    Tendsto (fun n => ∫ x in Ω, f n x ∂μ) atTop (𝓝 (∑ i, L i)) := by
  classical
  let U : ℕ → Set X := fun n => ⋃ i, S n i
  have hUmeas (n : ℕ) : MeasurableSet (U n) :=
    MeasurableSet.iUnion (hS n)
  have hUsub (n : ℕ) : U n ⊆ Ω := by
    intro x hx
    rcases mem_iUnion.mp hx with ⟨i, hi⟩
    exact hsub n i hi
  have hextfinite (n : ℕ) : μ (Ω \ U n) < ∞ :=
    (measure_mono sdiff_subset).trans_lt hfinite
  have hmeasure (n : ℕ) :
      (μ (Ω \ U n)).toReal ≤ (μ Ω).toReal :=
    ENNReal.toReal_mono (ne_of_lt hfinite) (measure_mono sdiff_subset)
  have hbound :
      ∀ᶠ n in atTop,
        ‖∫ x in Ω \ U n, f n x ∂μ‖ ≤ (μ Ω).toReal * b n := by
    filter_upwards [hsmall] with n hn
    have hnorm :=
      norm_setIntegral_le_of_norm_le_const
        (f := f n) (C := b n) (μ := μ) (hextfinite n)
        (fun x hx => by
          simpa only [Real.norm_eq_abs] using hn x hx)
    change ‖∫ x in Ω \ U n, f n x ∂μ‖ ≤
      b n * (μ (Ω \ U n)).toReal at hnorm
    calc
      ‖∫ x in Ω \ U n, f n x ∂μ‖
          ≤ b n * (μ (Ω \ U n)).toReal := hnorm
      _ ≤ b n * (μ Ω).toReal :=
        mul_le_mul_of_nonneg_left (hmeasure n) (hb n)
      _ = (μ Ω).toReal * b n := mul_comm _ _
  have hboundlim :
      Tendsto (fun n => (μ Ω).toReal * b n) atTop (𝓝 0) := by
    simpa using
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (μ Ω).toReal) atTop
          (𝓝 (μ Ω).toReal)).mul hb0
  have hextnorm :
      Tendsto (fun n => ‖∫ x in Ω \ U n, f n x ∂μ‖)
        atTop (𝓝 0) :=
    squeeze_zero'
      (Eventually.of_forall fun n => norm_nonneg _)
      hbound hboundlim
  have hext :
      Tendsto (fun n => ∫ x in Ω \ U n, f n x ∂μ)
        atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hextnorm
  have hsum :
      Tendsto (fun n => ∑ i, ∫ x in S n i, f n x ∂μ)
        atTop (𝓝 (∑ i, L i)) := by
    exact tendsto_finsetSum Finset.univ (fun i _ => hcore i)
  have hpartition :
      ∀ᶠ n in atTop,
        (∑ i, ∫ x in S n i, f n x ∂μ) +
          (∫ x in Ω \ U n, f n x ∂μ) =
          ∫ x in Ω, f n x ∂μ := by
    filter_upwards [hf] with n hn
    have hcores :
        (∫ x in U n, f n x ∂μ) =
          ∑ i, ∫ x in S n i, f n x ∂μ := by
      exact integral_iUnion_fintype (hS n) (hdisj n)
        (fun i => hn.mono_set (hsub n i))
    have hdiff :=
      setIntegral_sdiff (hUmeas n) hn (hUsub n)
    rw [hcores] at hdiff
    linarith
  have htotal := (hsum.add hext).congr' hpartition
  simpa only [add_zero] using htotal

end RadialPower.ReducedEquations
