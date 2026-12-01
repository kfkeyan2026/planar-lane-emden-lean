import LinearCoreMeasurableMoment
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology

namespace PlanarArxiv.Construction

open RadialPower.ProjectedLinear

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem paperCore_tendsto_of_subsequences
    {u : ℕ → ℝ} {a : ℝ}
    (h : ∀ s : ℕ → ℕ, StrictMono s →
      ∃ t : ℕ → ℕ, StrictMono t ∧
        Tendsto (fun n => u (s (t n))) atTop (𝓝 a)) :
    Tendsto u atTop (𝓝 a) := by
  by_contra hn
  obtain ⟨V, hV, hf⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨s, hs, hsV⟩ := extraction_of_frequently_atTop hf
  obtain ⟨t, _, ht⟩ := h s hs
  have he : ∀ᶠ n : ℕ in atTop, u (s (t n)) ∈ V := ht.eventually hV
  obtain ⟨n, hnV⟩ := he.exists
  exact hsV (t n) hnV

theorem physical_core_log_moment_of_local_L1
    {m ρ A M : ℝ} (hm : 2 < m) (hρ : 0 < ρ) (hA : 0 ≤ A) (hM : 0 ≤ M)
    {δ : ℕ → ℝ} (hd : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (ξ : ℕ → E) (q w : ℕ → E → ℝ) (Q W : E → ℝ)
    (hqc : ∀ n, ContinuousOn (q n) (ball (ξ n) ρ))
    (hwm : ∀ n, AEStronglyMeasurable (w n) (volume.restrict (ball (ξ n) ρ)))
    (hqb : ∀ᶠ n in atTop, ∀ y ∈ ball (0 : E) (ρ / δ n),
      |δ n ^ 2 * q n (ξ n + δ n • y)| ≤ A * (1 + ‖y‖) ^ (-m))
    (hwb : ∀ n, ∀ x ∈ ball (ξ n) ρ, |w n x| ≤ M)
    (hQm : AEStronglyMeasurable Q)
    (hq : ∀ R : ℝ, 0 < R →
      Tendsto (fun n => eLpNorm (fun y => δ n ^ 2 * q n (ξ n + δ n • y) - Q y)
        1 (volume.restrict (ball (0 : E) R))) atTop (𝓝 0))
    (hw : ∀ y, Tendsto (fun n => w n (ξ n + δ n • y)) atTop (𝓝 (W y))) :
    (∀ᶠ n in atTop, IntegrableOn
      (fun x => Real.log (‖x - ξ n‖ / δ n) * q n x * w n x) (ball (ξ n) ρ)) ∧
    Integrable (fun y => Real.log ‖y‖ * Q y * W y) ∧
    Tendsto (fun n => ∫ x in ball (ξ n) ρ,
      Real.log (‖x - ξ n‖ / δ n) * q n x * w n x) atTop
      (𝓝 (∫ y : E, Real.log ‖y‖ * Q y * W y)) := by
  classical
  let C (n : ℕ) : Set E := ball 0 (ρ / δ n)
  let qr (n : ℕ) (y : E) := δ n ^ 2 * q n (ξ n + δ n • y)
  let wr (n : ℕ) (y : E) := w n (ξ n + δ n • y)
  let u (n : ℕ) : E → ℝ := (C n).indicator (qr n)
  let v (n : ℕ) : E → ℝ := (C n).indicator (wr n)
  let D (y : E) := A * (1 + ‖y‖) ^ (-m)
  let B (y : E) := A * M * coreLogDensity m ‖y‖
  let F (n : ℕ) (y : E) := Real.log ‖y‖ * u n y * v n y
  let G (y : E) := Real.log ‖y‖ * Q y * W y

  have hmap (n : ℕ) :
      MapsTo (fun y : E => ξ n + δ n • y) (C n) (ball (ξ n) ρ) :=
    fun y hy => (affine_core_mem_iff (hd n) (ξ n) y ρ).mpr hy
  have hqc' (n : ℕ) : ContinuousOn (qr n) (C n) := by
    have hc : Continuous (fun y : E => ξ n + δ n • y) :=
      continuous_const.add (continuous_id.const_smul (δ n))
    exact ((hqc n).comp hc.continuousOn (hmap n)).const_mul (δ n ^ 2)
  have hwm' (n : ℕ) : AEStronglyMeasurable (wr n) (volume.restrict (C n)) :=
    core_aestronglyMeasurable_affine (hd n) (ξ n) ρ (hwm n)
  have hum (n : ℕ) : AEStronglyMeasurable (u n) :=
    (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
      ((hqc' n).aestronglyMeasurable measurableSet_ball)
  have hvm (n : ℕ) : AEStronglyMeasurable (v n) :=
    (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr (hwm' n)
  have hWm : AEStronglyMeasurable W :=
    growing_core_limit_measurable hd hδ hρ hwm' hw
  have hvlim (y : E) : Tendsto (fun n => v n y) atTop (𝓝 (W y)) := by
    apply (hw y).congr'
    filter_upwards [growing_core_eventually_contains hd hδ hρ y] with n hn
    simp only [v, indicator_of_mem (show y ∈ C n from hn), wr]
  have hvb (n : ℕ) (y : E) : |v n y| ≤ M := by
    by_cases hy : y ∈ C n
    · simpa only [v, indicator_of_mem hy, wr] using hwb n _ (hmap n hy)
    · simpa only [v, indicator_of_notMem hy, abs_zero] using hM
  have hWb (y : E) : |W y| ≤ M := by
    apply le_of_tendsto (hvlim y).abs
    exact Eventually.of_forall (fun n => hvb n y)
  have hub : ∀ᶠ n in atTop, ∀ y, |u n y| ≤ D y := by
    filter_upwards [hqb] with n hn y
    by_cases hy : y ∈ C n
    · simpa only [u, indicator_of_mem hy, qr, D] using hn y hy
    · simp only [u, indicator_of_notMem hy, abs_zero, D]
      positivity

  have hlocal (R : ℝ) (hR : 0 < R) :
      TendstoInMeasure (volume.restrict (ball (0 : E) R)) u atTop Q := by
    have hRδ : Tendsto (fun n => R * δ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hδ.const_mul R
    have hsub : ∀ᶠ n in atTop, ball (0 : E) R ⊆ C n := by
      filter_upwards [hRδ.eventually (Iio_mem_nhds hρ)] with n hn y hy
      have hn' : R * δ n < ρ := hn
      have hy' : ‖y‖ < R := by
        simpa only [mem_ball, dist_zero_right] using hy
      have hlt : ‖y‖ < ρ / δ n :=
        hy'.trans ((lt_div_iff₀ (hd n)).mpr hn')
      simpa only [C, mem_ball, dist_zero_right] using hlt
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
      (fun n => (hum n).mono_measure Measure.restrict_le_self)
      (hQm.mono_measure Measure.restrict_le_self)
    apply (hq R hR).congr'
    filter_upwards [hsub] with n hn
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    change qr n y - Q y = u n y - Q y
    simp only [u, indicator_of_mem (hn hy)]

  have hballs (k : ℕ) : 0 < (k : ℝ) + 1 := by positivity
  have hexhaust (y : E) : ∃ k : ℕ, y ∈ ball (0 : E) ((k : ℝ) + 1) := by
    obtain ⟨k, hk⟩ := exists_nat_gt ‖y‖
    exact ⟨k, by
      rw [mem_ball, dist_zero_right]
      linarith⟩
  have hQb : ∀ᵐ y ∂(volume : Measure E), |Q y| ≤ D y := by
    have hball (k : ℕ) :
        ∀ᵐ y ∂(volume.restrict (ball (0 : E) ((k : ℝ) + 1))),
          |Q y| ≤ D y := by
      obtain ⟨s, hs, hsl⟩ :=
        (hlocal ((k : ℝ) + 1) (hballs k)).exists_seq_tendsto_ae
      filter_upwards [hsl] with y hy
      exact le_of_tendsto hy.abs
        ((hs.tendsto_atTop.eventually hub).mono (fun _ hn => hn y))
    have hall : ∀ᵐ y ∂(volume : Measure E),
        ∀ k : ℕ, y ∈ ball (0 : E) ((k : ℝ) + 1) → |Q y| ≤ D y :=
      ae_all_iff.mpr (fun k => (ae_restrict_iff' measurableSet_ball).mp (hball k))
    filter_upwards [hall] with y hy
    obtain ⟨k, hk⟩ := hexhaust y
    exact hy k hk

  have hB : Integrable B := (core_log_plane_integrable hm).const_mul (A * M)
  have hBn (y : E) : 0 ≤ B y :=
    mul_nonneg (mul_nonneg hA hM) (core_log_density_nonneg m (norm_nonneg y))
  have hbound (y : E) (a b : ℝ) (ha : |a| ≤ D y) (hb : |b| ≤ M) :
      ‖Real.log ‖y‖ * a * b‖ ≤ B y := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc
      _ ≤ |Real.log ‖y‖| * D y * M :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) hb
          (abs_nonneg _) (by dsimp [D]; positivity)
      _ ≤ (1 + |Real.log ‖y‖|) * D y * M := by
        gcongr
        linarith
      _ = B y := by dsimp [B, D, coreLogDensity]; ring
  have hlog : Measurable (fun y : E => Real.log ‖y‖) :=
    Real.measurable_log.comp continuous_norm.measurable
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) :=
    (hlog.aestronglyMeasurable.mul (hum n)).mul (hvm n)
  have hGm : AEStronglyMeasurable G :=
    (hlog.aestronglyMeasurable.mul hQm).mul hWm
  have hFb : ∀ᶠ n in atTop, ∀ y, ‖F n y‖ ≤ B y :=
    hub.mono (fun n hn y => hbound y _ _ (hn y) (hvb n y))
  have hGb : ∀ᵐ y ∂(volume : Measure E), ‖G y‖ ≤ B y :=
    hQb.mono (fun y hy => hbound y _ _ hy (hWb y))
  have hGI : Integrable G := hB.mono' hGm hGb
  have hFI : ∀ᶠ n in atTop, Integrable (F n) :=
    hFb.mono (fun n hn => hB.mono' (hFm n) (ae_of_all _ hn))

  let H (y : E) := 2 * B y
  let err (n : ℕ) (y : E) := ‖F n y - G y‖
  have hH : Integrable H := hB.const_mul 2
  have hHn (y : E) : 0 ≤ H y := mul_nonneg (by norm_num) (hBn y)
  have hem (n : ℕ) : AEStronglyMeasurable (err n) :=
    ((hFm n).sub hGm).norm
  have heb : ∀ᶠ n in atTop, ∀ᵐ y ∂(volume : Measure E), err n y ≤ H y := by
    filter_upwards [hFb] with n hn
    filter_upwards [hGb] with y hy
    calc
      err n y ≤ ‖F n y‖ + ‖G y‖ := norm_sub_le _ _
      _ ≤ B y + B y := add_le_add (hn y) hy
      _ = H y := by simp only [H, two_mul]

  have helocal (R : ℝ) (hR : 0 < R) :
      Tendsto (fun n => ∫ y in ball (0 : E) R, err n y) atTop (𝓝 0) := by
    let μ : Measure E := volume.restrict (ball (0 : E) R)
    apply paperCore_tendsto_of_subsequences
    intro s hs
    obtain ⟨t, ht, hae⟩ := ((hlocal R hR).comp hs.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨t, ht, ?_⟩
    have hst := hs.tendsto_atTop.comp ht.tendsto_atTop
    have hm' : ∀ᶠ n in atTop, AEStronglyMeasurable (err (s (t n))) μ :=
      Eventually.of_forall (fun n => (hem (s (t n))).mono_measure Measure.restrict_le_self)
    have hb' : ∀ᶠ n in atTop, ∀ᵐ y ∂μ, ‖err (s (t n)) y‖ ≤ H y := by
      filter_upwards [hst.eventually heb] with n hn
      have hr : ∀ᵐ y ∂μ, err (s (t n)) y ≤ H y :=
        ae_mono Measure.restrict_le_self hn
      filter_upwards [hr] with y hy
      simpa only [err, Real.norm_eq_abs, abs_abs] using hy
    have hl' : ∀ᵐ y ∂μ, Tendsto (fun n => err (s (t n)) y) atTop (𝓝 (0 : ℝ)) := by
      filter_upwards [hae] with y hy
      have hv' : Tendsto (fun n => v (s (t n)) y) atTop (𝓝 (W y)) :=
        (hvlim y).comp hst
      have hf' : Tendsto (fun n => F (s (t n)) y) atTop (𝓝 (G y)) :=
        (hy.const_mul (Real.log ‖y‖)).mul hv'
      simpa only [err, sub_self, norm_zero] using (hf'.sub_const (G y)).norm
    have h := tendsto_integral_filter_of_dominated_convergence
      H hm' hb' (hH.integrableOn : Integrable H μ) hl'
    simpa only [μ, integral_zero] using h

  let S (k : ℕ) : Set E := ball 0 ((k : ℝ) + 1)
  let tail (k : ℕ) : E → ℝ := (S k)ᶜ.indicator H
  have hSi (k : ℕ) : MeasurableSet (S k) := measurableSet_ball
  have htailI (k : ℕ) : Integrable (tail k) := hH.indicator (hSi k).compl
  have htail : Tendsto (fun k => ∫ y : E, tail k y) atTop (𝓝 0) := by
    have hb' : ∀ᶠ k in atTop, ∀ᵐ y ∂(volume : Measure E), ‖tail k y‖ ≤ H y := by
      apply Eventually.of_forall
      intro k
      apply ae_of_all
      intro y
      by_cases hy : y ∈ (S k)ᶜ
      · simpa only [tail, indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (hHn y)]
          using le_rfl
      · simpa only [tail, indicator_of_notMem hy, norm_zero] using hHn y
    have hl' : ∀ᵐ y ∂(volume : Measure E),
        Tendsto (fun k => tail k y) atTop (𝓝 (0 : ℝ)) := by
      apply ae_of_all
      intro y
      obtain ⟨k, hk⟩ := hexhaust y
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop k] with j hj
      have hy : y ∈ S j := by
        have hk' : ‖y‖ < (k : ℝ) + 1 := by
          simpa only [mem_ball, dist_zero_right] using hk
        have hj' : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        change y ∈ ball (0 : E) ((j : ℝ) + 1)
        rw [mem_ball, dist_zero_right]
        linarith
      simp only [tail, indicator_of_notMem (show y ∉ (S j)ᶜ from fun h => h hy)]
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence H
        (Eventually.of_forall (fun k => (htailI k).aestronglyMeasurable)) hb' hH hl')

  have ht : Tendsto (fun n => ∫ y : E, F n y) atTop (𝓝 (∫ y : E, G y)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hsmall : ∀ᶠ k in atTop, (∫ y : E, tail k y) < ε / 2 :=
      htail.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
    obtain ⟨k, hk⟩ := hsmall.exists
    have hloc : ∀ᶠ n in atTop, (∫ y in S k, err n y) < ε / 2 :=
      (helocal ((k : ℝ) + 1) (hballs k)).eventually
        (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
    filter_upwards [hFI, heb, hloc] with n hn hbn hln
    have hei : Integrable (err n) := (hn.sub hGI).norm
    have hcut : Integrable ((S k).indicator (err n)) := hei.indicator (hSi k)
    have hsplit :
        (∫ y : E, err n y) ≤ (∫ y in S k, err n y) + ∫ y : E, tail k y := by
      rw [← integral_indicator (hSi k), ← integral_add hcut (htailI k)]
      apply integral_mono_ae hei (hcut.add (htailI k))
      filter_upwards [hbn] with y hy
      change err n y ≤ (S k).indicator (err n) y + (S k)ᶜ.indicator H y
      by_cases hs : y ∈ S k
      · simp [hs]
      · simpa [hs] using hy
    have hdist : dist (∫ y : E, F n y) (∫ y : E, G y) ≤ ∫ y : E, err n y := by
      rw [dist_eq_norm, ← integral_sub hn hGI]
      exact norm_integral_le_integral_norm _
    linarith

  have hFindicator (n : ℕ) :
      F n = (C n).indicator (fun y => Real.log ‖y‖ * qr n y * wr n y) := by
    funext y
    by_cases hy : y ∈ C n <;> simp [F, u, v, hy]
  refine ⟨?_, hGI, ?_⟩
  · filter_upwards [hFI] with n hn
    rw [hFindicator] at hn
    have hi := (integrable_indicator_iff measurableSet_ball).mp hn
    apply (plane_core_integrable_affine_iff _ (hd n) (ξ n) ρ).mpr
    apply (hi.const_mul (δ n ^ 2)⁻¹).congr
    filter_upwards [] with y
    dsimp [qr, wr]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hd n),
      mul_div_cancel_left₀ _ (hd n).ne']
    field_simp [(hd n).ne']
  · have he :
        (fun n => ∫ x in ball (ξ n) ρ,
          Real.log (‖x - ξ n‖ / δ n) * q n x * w n x) =
        (fun n => ∫ y : E, F n y) := by
      funext n
      rw [hFindicator n, integral_indicator measurableSet_ball]
      exact core_log_moment_affine (q n) (w n) (hd n) (ξ n) ρ
    rw [he]
    exact ht

end PlanarArxiv.Construction
