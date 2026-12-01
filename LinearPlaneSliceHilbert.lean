import LinearHilbertEven
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace RadialPower.ProjectedLinear

noncomputable def sliceHilbert (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  hilbertTransform (fun t : ℝ => f (z.1, t)) z.2

theorem sliceHilbert_even_pow_uniform (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : ℝ × ℝ → ℝ), ContDiff ℝ 1 f → HasCompactSupport f →
        Integrable
          (fun z : ℝ × ℝ => sliceHilbert f z ^ (2 * n))
          (volume.prod volume) ∧
        (∫ z : ℝ × ℝ, sliceHilbert f z ^ (2 * n)
          ∂volume.prod volume) ≤
          C * (∫ z : ℝ × ℝ, f z ^ (2 * n)
            ∂volume.prod volume) := by
  obtain ⟨C, hC, hCb⟩ := hilbertTransform_even_pow_uniform n hn
  refine ⟨C, hC, ?_⟩
  intro f hf hfc

  have heven : Even (2 * n) := ⟨n, by omega⟩
  have hexp : 2 * n ≠ 0 := by omega

  have hsliceEmbedding (a : ℝ) :
      Topology.IsClosedEmbedding (fun t : ℝ => (a, t)) := by
    have hrange :
        Set.range (fun t : ℝ => (a, t)) =
          {z : ℝ × ℝ | z.1 = a} := by
      ext z
      constructor
      · rintro ⟨t, rfl⟩
        rfl
      · intro hz
        exact ⟨z.2, Prod.ext hz.symm rfl⟩
    refine ⟨isEmbedding_prodMkRight a, ?_⟩
    rw [hrange]
    exact isClosed_eq continuous_fst continuous_const

  have hsliceDiff (a : ℝ) :
      ContDiff ℝ 1 (fun t : ℝ => f (a, t)) := by
    exact hf.comp (contDiff_const.prodMk contDiff_id)

  have hsliceSupport (a : ℝ) :
      HasCompactSupport (fun t : ℝ => f (a, t)) := by
    simpa only [Function.comp_def] using
      hfc.comp_isClosedEmbedding (hsliceEmbedding a)

  have hsliceEstimate (a : ℝ) :
      Integrable (fun t : ℝ => sliceHilbert f (a, t) ^ (2 * n)) ∧
        (∫ t : ℝ, sliceHilbert f (a, t) ^ (2 * n)) ≤
          C * (∫ t : ℝ, f (a, t) ^ (2 * n)) := by
    simpa only [sliceHilbert] using
      hCb (fun t : ℝ => f (a, t))
        (hsliceDiff a) (hsliceSupport a)

  let G : (ℝ × ℝ) × ℝ → ℝ :=
    fun p => (f (p.1.1, p.1.2 + p.2) -
      f (p.1.1, p.1.2 - p.2)) / p.2

  have hplus :
      Continuous (fun p : (ℝ × ℝ) × ℝ =>
        (p.1.1, p.1.2 + p.2)) :=
    continuous_fst.fst.prodMk
      (continuous_fst.snd.add continuous_snd)

  have hminus :
      Continuous (fun p : (ℝ × ℝ) × ℝ =>
        (p.1.1, p.1.2 - p.2)) :=
    continuous_fst.fst.prodMk
      (continuous_fst.snd.sub continuous_snd)

  have hG : StronglyMeasurable G := by
    exact
      (((hf.continuous.comp hplus).measurable.sub
        (hf.continuous.comp hminus).measurable).div
          continuous_snd.measurable).stronglyMeasurable

  have hsliceMeasurable : StronglyMeasurable (sliceHilbert f) := by
    have hI :
        StronglyMeasurable
          (fun z : ℝ × ℝ =>
            ∫ t : ℝ, G (z, t)
              ∂volume.restrict (Ioi (0 : ℝ))) :=
      hG.integral_prod_right'
    change StronglyMeasurable
      (fun z : ℝ × ℝ =>
        Real.pi⁻¹ *
          ∫ t in Ioi (0 : ℝ),
            (f (z.1, z.2 + t) - f (z.1, z.2 - t)) / t)
    simpa only [G, Pi.mul_def] using
      (stronglyMeasurable_const.mul hI :
        StronglyMeasurable
          ((fun _ : ℝ × ℝ => Real.pi⁻¹) *
            (fun z : ℝ × ℝ =>
              ∫ t : ℝ, G (z, t)
                ∂volume.restrict (Ioi (0 : ℝ)))))

  let H : ℝ × ℝ → ℝ :=
    fun z => sliceHilbert f z ^ (2 * n)

  have hHmeasurable : StronglyMeasurable H :=
    hsliceMeasurable.pow (2 * n)

  have hHnonneg (z : ℝ × ℝ) : 0 ≤ H z :=
    heven.pow_nonneg (sliceHilbert f z)

  have hInput :
      Integrable (fun z : ℝ × ℝ => f z ^ (2 * n))
        (volume.prod volume) := by
    have hSupport :
        HasCompactSupport (fun z : ℝ × ℝ => f z ^ (2 * n)) :=
      hfc.comp_left (g := fun x : ℝ => x ^ (2 * n))
        (by simp [hexp])
    exact (hf.continuous.pow (2 * n)).integrable_of_hasCompactSupport
      (μ := volume.prod volume) hSupport

  let F : ℝ → ℝ :=
    fun a => ∫ t : ℝ, f (a, t) ^ (2 * n)

  have hInputNorm (a : ℝ) :
      (∫ t : ℝ, ‖f (a, t) ^ (2 * n)‖) = F a := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by
      change ‖f (a, t) ^ (2 * n)‖ = f (a, t) ^ (2 * n)
      rw [Real.norm_eq_abs,
        abs_of_nonneg (heven.pow_nonneg (f (a, t)))]

  have hF : Integrable F := by
    simpa only [hInputNorm] using hInput.integral_norm_prod_left

  let J : ℝ → ℝ :=
    fun a => ∫ t : ℝ, ‖H (a, t)‖

  have hJmeasurable : StronglyMeasurable J :=
    hHmeasurable.norm.integral_prod_right'

  have hJnonneg (a : ℝ) : 0 ≤ J a :=
    integral_nonneg (fun t => norm_nonneg (H (a, t)))

  have hJ_eq (a : ℝ) :
      J a = ∫ t : ℝ, H (a, t) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by
      change ‖H (a, t)‖ = H (a, t)
      rw [Real.norm_eq_abs, abs_of_nonneg (hHnonneg (a, t))]

  have hJbound (a : ℝ) : J a ≤ C * F a := by
    rw [hJ_eq]
    exact (hsliceEstimate a).2

  have hDominating : Integrable (fun a : ℝ => C * F a) :=
    hF.const_mul C

  have hJ : Integrable J := by
    apply hDominating.mono' hJmeasurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun a => by
      change ‖J a‖ ≤ C * F a
      rw [Real.norm_eq_abs, abs_of_nonneg (hJnonneg a)]
      exact hJbound a

  have hFull : Integrable H (volume.prod volume) := by
    apply (MeasureTheory.integrable_prod_iff
      hHmeasurable.aestronglyMeasurable).mpr
    refine ⟨?_, hJ⟩
    exact Filter.Eventually.of_forall fun a => (hsliceEstimate a).1

  have hOuter :
      Integrable (fun a : ℝ => ∫ t : ℝ, H (a, t)) := by
    have heq : J = (fun a : ℝ => ∫ t : ℝ, H (a, t)) :=
      funext hJ_eq
    exact heq ▸ hJ

  refine ⟨hFull, ?_⟩
  change (∫ z : ℝ × ℝ, H z ∂volume.prod volume) ≤
    C * (∫ z : ℝ × ℝ, f z ^ (2 * n) ∂volume.prod volume)
  rw [MeasureTheory.integral_prod H hFull,
    MeasureTheory.integral_prod
      (fun z : ℝ × ℝ => f z ^ (2 * n)) hInput]
  calc
    (∫ a : ℝ, ∫ t : ℝ, H (a, t)) ≤
        ∫ a : ℝ, C * F a := by
      apply integral_mono hOuter hDominating
      intro a
      change (∫ t : ℝ, H (a, t)) ≤ C * F a
      rw [← hJ_eq]
      exact hJbound a
    _ = C * (∫ a : ℝ, F a) := integral_const_mul C F
    _ = C * (∫ a : ℝ, ∫ t : ℝ, f (a, t) ^ (2 * n)) := rfl

end RadialPower.ProjectedLinear
