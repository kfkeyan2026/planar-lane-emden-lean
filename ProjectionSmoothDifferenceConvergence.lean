import ProjectionSmoothDifferenceEnergy
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open MeasureTheory Filter Set Metric Topology Function
open scoped ENNReal NNReal Pointwise BigOperators

namespace RadialPower.ProjectionBoundaryRegularity

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private lemma eLpNorm_two_sq (g : E → ℝ) :
    eLpNorm g 2 volume ^ (2 : ℕ) =
      ∫⁻ x, (‖g x‖ₑ : ℝ≥0∞) ^ (2 : ℕ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  norm_num only [ENNReal.toReal_ofNat]
  simp only [← ENNReal.rpow_natCast]
  rw [← ENNReal.rpow_mul]
  norm_num

omit [NeZero d] in
/-- Strong continuity of translations of an L² function. -/
theorem tendsto_eLpNorm_translate_sub
    {g : E → ℝ} (hg : MemLp g 2 volume) (e : E) :
    Tendsto
      (fun t : ℝ => eLpNorm (fun x => g (x + t • e) - g x) 2 volume)
      (𝓝 0) (𝓝 0) := by
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let G : Lp ℝ 2 (volume : Measure E) := hg.toLp g
  let T : ℝ → C(E, E) := fun t =>
    ⟨fun x => x + t • e, continuous_id.add continuous_const⟩
  have hT : Continuous T := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.add (continuous_fst.smul continuous_const)
  have hMP (t : ℝ) : MeasurePreserving (T t) volume volume :=
    measurePreserving_add_right volume (t • e)
  have hC :
      Continuous (fun t => Lp.compMeasurePreserving (T t) (hMP t) G) :=
    continuous_const.compMeasurePreservingLp hT hMP (by norm_num)
  have hdist :
      Tendsto
        (fun t => edist
          (Lp.compMeasurePreserving (T t) (hMP t) G)
          (Lp.compMeasurePreserving (T 0) (hMP 0) G))
        (𝓝 0) (𝓝 0) := by
    have hconstant :
        Tendsto
          (fun _ : ℝ => Lp.compMeasurePreserving (T 0) (hMP 0) G)
          (𝓝 0)
          (𝓝 (Lp.compMeasurePreserving (T 0) (hMP 0) G)) :=
      tendsto_const_nhds
    simpa only [edist_self] using
      (hC.continuousAt (x := 0)).tendsto.edist hconstant
  have hcoe (t : ℝ) :
      (fun x => (Lp.compMeasurePreserving (T t) (hMP t) G) x) =ᵐ[volume]
        fun x => g (x + t • e) := by
    refine (Lp.coeFn_compMeasurePreserving G (hMP t)).trans ?_
    exact (hMP t).quasiMeasurePreserving.ae (hg.coeFn_toLp)
  have heq (t : ℝ) :
      edist
          (Lp.compMeasurePreserving (T t) (hMP t) G)
          (Lp.compMeasurePreserving (T 0) (hMP 0) G) =
        eLpNorm (fun x => g (x + t • e) - g x) 2 volume := by
    rw [Lp.edist_def]
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub
      (Lp.compMeasurePreserving (T t) (hMP t) G)
      (Lp.compMeasurePreserving (T 0) (hMP 0) G), hcoe t, hcoe 0]
      with x hx ht hzero
    simp only [Pi.sub_apply, ht, hzero, zero_smul, add_zero]
  simpa only [heq] using hdist

omit [NeZero d] in
private lemma differenceQuotient_error_sq_bound
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin d)
    {h : ℝ} (hh : h ≠ 0) (a : ℝ≥0∞)
    (ha :
      ∀ s ∈ Ioc (0 : ℝ) 1,
        eLpNorm
          (fun x =>
            fderiv ℝ f (x + (s * h) • EuclideanSpace.single i 1)
                (EuclideanSpace.single i 1) -
              fderiv ℝ f x (EuclideanSpace.single i 1))
          2 volume ≤ a) :
    eLpNorm
        (fun x => differenceQuotient i h f x -
          fderiv ℝ f x (EuclideanSpace.single i 1))
        2 volume ^ (2 : ℕ) ≤ a ^ (2 : ℕ) := by
  let e : E := EuclideanSpace.single i 1
  let D : E → ℝ := fun x => fderiv ℝ f x e
  let R : E → ℝ → ℝ := fun x s => D (x + (s * h) • e) - D x
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hμ : μ univ = 1 := by
    simp [μ, Real.volume_Ioc]
  let : IsProbabilityMeasure μ := ⟨hμ⟩
  have hD : Continuous D :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hR (x : E) : Continuous (R x) :=
    (hD.comp
      (continuous_const.add
        ((continuous_id.mul continuous_const).smul continuous_const))).sub
      continuous_const
  have hRi (x : E) : Integrable (R x) μ :=
    (hR x).integrableOn_Ioc
  have hR2i (x : E) : Integrable (fun s => R x s ^ 2) μ :=
    ((hR x).pow 2).integrableOn_Ioc
  have hFTC (x : E) :
      differenceQuotient i h f x - D x = ∫ s, R x s ∂μ := by
    rw [integral_sub (by
      exact (hD.comp
        (continuous_const.add
          ((continuous_id.mul continuous_const).smul continuous_const))).integrableOn_Ioc)
      (integrable_const _)]
    simp only [integral_const, Measure.real, hμ, ENNReal.toReal_one, one_smul]
    exact congrArg (fun z : ℝ => z - D x)
      (differenceQuotient_eq_integral_partialDeriv hf i hh x)
  have hconvex : ConvexOn ℝ univ (fun t : ℝ => t ^ 2) :=
    Even.convexOn_pow ⟨1, by ring⟩
  have hpoint (x : E) :
      (‖differenceQuotient i h f x - D x‖ₑ : ℝ≥0∞) ^ (2 : ℕ) ≤
        ∫⁻ s, (‖R x s‖ₑ : ℝ≥0∞) ^ (2 : ℕ) ∂μ := by
    have hj :
        (∫ s, R x s ∂μ) ^ 2 ≤ ∫ s, R x s ^ 2 ∂μ :=
      hconvex.map_integral_le
        (continuous_pow 2).continuousOn isClosed_univ
        (Eventually.of_forall fun _ => mem_univ _)
        (hRi x) (hR2i x)
    have hconvert :
        ENNReal.ofReal (∫ s, R x s ^ 2 ∂μ) =
          ∫⁻ s, (‖R x s‖ₑ : ℝ≥0∞) ^ (2 : ℕ) ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal (hR2i x)
        (Eventually.of_forall fun _ => sq_nonneg _)]
      apply lintegral_congr_ae
      exact Eventually.of_forall fun s => by
        change ENNReal.ofReal (R x s ^ 2) =
          (‖R x s‖ₑ : ℝ≥0∞) ^ (2 : ℕ)
        rw [Real.enorm_eq_ofReal_abs,
          ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
    rw [Real.enorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs, hFTC, ← hconvert]
    exact ENNReal.ofReal_le_ofReal hj
  have hpair :
      Measurable
        (fun p : E × ℝ => (‖R p.1 p.2‖ₑ : ℝ≥0∞) ^ (2 : ℕ)) := by
    have hc : Continuous (fun p : E × ℝ => R p.1 p.2) :=
      (hD.comp
        (continuous_fst.add
          ((continuous_snd.mul continuous_const).smul continuous_const))).sub
        (hD.comp continuous_fst)
    exact hc.measurable.enorm.pow_const 2
  rw [eLpNorm_two_sq]
  calc
    (∫⁻ x, (‖differenceQuotient i h f x - D x‖ₑ : ℝ≥0∞) ^ (2 : ℕ))
        ≤ ∫⁻ x, ∫⁻ s, (‖R x s‖ₑ : ℝ≥0∞) ^ (2 : ℕ) ∂μ :=
      lintegral_mono hpoint
    _ = ∫⁻ s, ∫⁻ x, (‖R x s‖ₑ : ℝ≥0∞) ^ (2 : ℕ)
          ∂(volume : Measure E) ∂μ :=
      lintegral_lintegral_swap hpair.aemeasurable
    _ ≤ ∫⁻ _s, a ^ (2 : ℕ) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [← eLpNorm_two_sq]
      exact pow_le_pow_left' (ha s hs) 2
    _ = a ^ (2 : ℕ) := by
      rw [lintegral_const, hμ, mul_one]

omit [NeZero d] in
/-- Strong L² convergence of directional difference quotients, requiring
only the selected directional derivative to belong to L². -/
theorem tendsto_eLpNorm_differenceQuotient_sub_partialDeriv
    {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (_hfLp : MemLp f 2 volume) (i : Fin d)
    (hD : MemLp
      (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) 2 volume) :
    Tendsto
      (fun h : ℝ =>
        eLpNorm
          (fun x => differenceQuotient i h f x -
            fderiv ℝ f x (EuclideanSpace.single i 1))
          2 volume)
      (𝓝[≠] 0) (𝓝 0) := by
  let e : E := EuclideanSpace.single i 1
  let D : E → ℝ := fun x => fderiv ℝ f x e
  have htranslation :
      Tendsto
        (fun t : ℝ => eLpNorm (fun x => D (x + t • e) - D x) 2 volume)
        (𝓝 0) (𝓝 0) :=
    tendsto_eLpNorm_translate_sub hD e
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le bot_le
  · intro b hb
    obtain ⟨a, ha0, hab⟩ := exists_between hb
    have hevent :
        ∀ᶠ t : ℝ in 𝓝 0,
          eLpNorm (fun x => D (x + t • e) - D x) 2 volume < a :=
      htranslation.eventually (eventually_lt_nhds ha0)
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.mp hevent
    have hballWithin :
        Metric.ball (0 : ℝ) δ ∈ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)
    have hsmall :
        ∀ᶠ h : ℝ in 𝓝[≠] 0, h ≠ 0 ∧ |h| < δ := by
      filter_upwards [self_mem_nhdsWithin, hballWithin] with h hh hnear
      refine ⟨hh, ?_⟩
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hnear
    filter_upwards [hsmall] with h hh
    have huniform :
        ∀ s ∈ Ioc (0 : ℝ) 1,
          eLpNorm (fun x => D (x + (s * h) • e) - D x) 2 volume ≤ a := by
      intro s hs
      apply le_of_lt
      apply hball
      have hsabs : |s| ≤ 1 := by
        rw [abs_of_pos hs.1]
        exact hs.2
      have hm : |s * h| < δ := by
        calc
          |s * h| = |s| * |h| := abs_mul _ _
          _ ≤ 1 * |h| := mul_le_mul_of_nonneg_right hsabs (abs_nonneg _)
          _ = |h| := one_mul _
          _ < δ := hh.2
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hm
    have hsq :=
      differenceQuotient_error_sq_bound hf i hh.1 a huniform
    have hle :
        eLpNorm
          (fun x => differenceQuotient i h f x -
            fderiv ℝ f x (EuclideanSpace.single i 1))
          2 volume ≤ a := by
      have hr := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      simp only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hr
      norm_num at hr
      exact hr
    exact hle.trans_lt hab

#print axioms tendsto_eLpNorm_translate_sub
#print axioms tendsto_eLpNorm_differenceQuotient_sub_partialDeriv

end RadialPower.ProjectionBoundaryRegularity
