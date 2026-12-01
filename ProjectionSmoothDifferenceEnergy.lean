import ProjectionTangentialTranslation
import DifferentialGeometry.External.DeGiorgi.SobolevSpace.Approximation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise BigOperators
namespace RadialPower.ProjectionBoundaryRegularity
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

def differenceQuotient (i : Fin d) (h : ℝ) (v : E → ℝ) : E → ℝ :=
  fun x => (v (x + h • EuclideanSpace.single i 1) - v x) / h

omit [NeZero d] in
lemma differenceQuotient_apply_of_ne (i : Fin d) {h : ℝ} (_hh : h ≠ 0)
    (v : E → ℝ) (x : E) :
    differenceQuotient i h v x = (v (x + h • EuclideanSpace.single i 1) - v x) / h := rfl

omit [NeZero d] in
lemma continuous_differenceQuotient_of_continuous (i : Fin d) (h : ℝ)
    {v : E → ℝ} (hv : Continuous v) : Continuous (differenceQuotient i h v) := by
  exact ((hv.comp (continuous_id.add continuous_const)).sub hv).div_const h

omit [NeZero d] in
lemma differenceQuotient_eq_integral_partialDeriv
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin d) {h : ℝ} (hh : h ≠ 0)
    (x : E) :
    differenceQuotient i h v x =
      ∫ s in Set.Ioc (0 : ℝ) 1,
        (fderiv ℝ v (x + (s * h) • EuclideanSpace.single i 1))
          (EuclideanSpace.single i 1) := by
  set e : E := EuclideanSpace.single i (1 : ℝ) with he
  have hdiff : Differentiable ℝ v := hv.differentiable_one
  set γ : ℝ → E := fun s => x + (s * h) • e with hγ_def
  have hγ_deriv : ∀ s, HasDerivAt γ (h • e) s := by
    intro s
    have h_mul_pre : HasDerivAt (fun t : ℝ => t * h) (1 * h) s :=
      (hasDerivAt_id s).mul_const h
    have h_mul : HasDerivAt (fun t : ℝ => t * h) h s := by
      simpa using h_mul_pre
    have hsmul : HasDerivAt (fun t : ℝ => (t * h) • e) (h • e) s := by
      simpa using h_mul.smul_const e
    simpa [γ] using hsmul.const_add x
  have hcomp_deriv : ∀ s, HasDerivAt (v ∘ γ)
      ((fderiv ℝ v (γ s)) (h • e)) s := by
    intro s
    have hv_at : HasFDerivAt v (fderiv ℝ v (γ s)) (γ s) :=
      (hdiff (γ s)).hasFDerivAt
    have h_comp : HasDerivAt (fun t : ℝ => v (γ t))
        ((fderiv ℝ v (γ s)) (h • e)) s :=
      hv_at.comp_hasDerivAt s (hγ_deriv s)
    exact h_comp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hcomp_deriv_factored : ∀ s,
      HasDerivAt (v ∘ γ) (h * (fderiv ℝ v (γ s)) e) s := by
    intro s
    have hcd := hcomp_deriv s
    have hfact : (fderiv ℝ v (γ s)) (h • e) = h * (fderiv ℝ v (γ s)) e := by
      rw [(fderiv ℝ v (γ s)).map_smul, smul_eq_mul]
    rw [hfact] at hcd
    exact hcd
  have hfd_cont : Continuous (fun y : E => fderiv ℝ v y) :=
    hv.continuous_fderiv one_ne_zero
  have hγ_cont : Continuous γ :=
    continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
  have hint_cont : Continuous (fun s : ℝ => (fderiv ℝ v (γ s)) e) :=
    (hfd_cont.comp hγ_cont).clm_apply continuous_const
  have h_intervalInt :
      IntervalIntegrable (fun s : ℝ => h * (fderiv ℝ v (γ s)) e)
        (volume : Measure ℝ) 0 1 := by
    refine (Continuous.continuousOn ?_).intervalIntegrable
    exact continuous_const.mul hint_cont
  have hFTC :
      ∫ s in (0 : ℝ)..1, h * (fderiv ℝ v (γ s)) e =
        (v ∘ γ) 1 - (v ∘ γ) 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := v ∘ γ) (f' := fun s => h * (fderiv ℝ v (γ s)) e)
      (a := 0) (b := 1) (fun s _ => hcomp_deriv_factored s) h_intervalInt
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = x + h • e := by
    simp [γ, one_mul]
  have hIoc :
      ∫ s in (0 : ℝ)..1, h * (fderiv ℝ v (γ s)) e =
        ∫ s in Set.Ioc (0 : ℝ) 1, h * (fderiv ℝ v (γ s)) e :=
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)
  have hPullConst :
      ∫ s in Set.Ioc (0 : ℝ) 1, h * (fderiv ℝ v (γ s)) e =
        h * ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e := by
    rw [integral_const_mul]
  have hCombined :
      h * ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e =
        v (x + h • e) - v x := by
    rw [← hPullConst, ← hIoc, hFTC, Function.comp, Function.comp, hγ0, hγ1]
  have hdiv : ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e =
        (v (x + h • e) - v x) / h := by
    have h1 :
        (h * ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e) / h =
          (v (x + h • e) - v x) / h := by
      rw [hCombined]
    have h2 :
        (h * ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e) / h =
          ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e := by
      rw [mul_comm, mul_div_assoc, div_self hh, mul_one]
    rw [← h2, h1]
  have hrewrite_goal :
      differenceQuotient i h v x =
        ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ v (γ s)) e := by
    rw [differenceQuotient_apply_of_ne (d := d) i hh v x]
    rw [hdiv]
  rw [hrewrite_goal]

omit [NeZero d] in
lemma sq_differenceQuotient_le_integral_sq_partialDeriv
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin d) {h : ℝ} (hh : h ≠ 0)
    (x : E) :
    (differenceQuotient i h v x) ^ 2 ≤
      ∫ s in Set.Ioc (0 : ℝ) 1,
        ((fderiv ℝ v (x + (s * h) • EuclideanSpace.single i 1))
          (EuclideanSpace.single i 1)) ^ 2 := by
  set e : E := EuclideanSpace.single i (1 : ℝ) with he
  set γ : ℝ → E := fun s => x + (s * h) • e with hγ_def
  set f : ℝ → ℝ := fun s => (fderiv ℝ v (γ s)) e with hf_def
  have hμprob :
      IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ]
    simp [Real.volume_Ioc]
  have hfd_cont : Continuous (fun y : E => fderiv ℝ v y) :=
    hv.continuous_fderiv one_ne_zero
  have hγ_cont : Continuous γ :=
    continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
  have hf_cont : Continuous f := by
    change Continuous (fun s => (fderiv ℝ v (γ s)) e)
    exact (hfd_cont.comp hγ_cont).clm_apply continuous_const
  have hf_int :
      Integrable f ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) :=
    hf_cont.integrableOn_Ioc (a := 0) (b := 1)
  have hf2_int :
      Integrable (fun s => f s ^ 2)
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
    have hcont : Continuous (fun s : ℝ => f s ^ 2) := hf_cont.pow 2
    exact hcont.integrableOn_Ioc (a := 0) (b := 1)
  have hFTC : differenceQuotient i h v x = ∫ s in Set.Ioc (0 : ℝ) 1, f s :=
    differenceQuotient_eq_integral_partialDeriv (d := d) hv i hh x
  have hsq_convex : ConvexOn ℝ Set.univ (fun t : ℝ => t ^ 2) := by
    refine Even.convexOn_pow (n := 2) ?_
    exact ⟨1, by ring⟩
  have hcont_on : ContinuousOn (fun t : ℝ => t ^ 2) Set.univ :=
    (continuous_pow 2).continuousOn
  have hfs :
      ∀ᵐ s : ℝ ∂((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)),
        f s ∈ (Set.univ : Set ℝ) := by
    filter_upwards with s using mem_univ _
  have hJensen :
      (∫ s in Set.Ioc (0 : ℝ) 1, f s) ^ 2 ≤
        ∫ s in Set.Ioc (0 : ℝ) 1, (f s) ^ 2 :=
    hsq_convex.map_integral_le hcont_on isClosed_univ hfs hf_int hf2_int
  rw [hFTC]
  exact hJensen

omit [NeZero d] in
theorem lintegral_enorm_sq_differenceQuotient_le_lintegral_enorm_sq_partialDeriv
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin d) {h : ℝ} (hh : h ≠ 0) :
    ∫⁻ x : E, (‖differenceQuotient i h v x‖ₑ : ℝ≥0∞) ^ 2 ∂(volume : Measure E) ≤
      ∫⁻ y : E,
        (‖(fderiv ℝ v y) (EuclideanSpace.single i 1)‖ₑ : ℝ≥0∞) ^ 2
        ∂(volume : Measure E) := by
  set e : E := EuclideanSpace.single i (1 : ℝ) with he
  set H : E → ℝ≥0∞ := fun y => (‖(fderiv ℝ v y) e‖ₑ : ℝ≥0∞) ^ 2 with hH_def
  have hfd_cont : Continuous (fun y : E => fderiv ℝ v y) :=
    hv.continuous_fderiv one_ne_zero
  have h_partial_cont : Continuous (fun y : E => (fderiv ℝ v y) e) :=
    hfd_cont.clm_apply continuous_const
  have hH_meas : Measurable H := by
    rw [hH_def]
    exact h_partial_cont.measurable.enorm.pow_const 2
  have hPair_meas :
      Measurable (fun p : E × ℝ => H (p.1 + (p.2 * h) • e)) := by
    have h1 : Measurable (fun p : E × ℝ => p.1) := measurable_fst
    have h2 : Measurable (fun p : E × ℝ => p.2) := measurable_snd
    have h3 : Measurable (fun p : E × ℝ => p.2 * h) :=
      h2.mul measurable_const
    have h4 : Measurable (fun p : E × ℝ => (p.2 * h) • e) :=
      h3.smul measurable_const
    have h5 : Measurable (fun p : E × ℝ => p.1 + (p.2 * h) • e) :=
      h1.add h4
    exact hH_meas.comp h5
  have hpt : ∀ x : E,
      (‖differenceQuotient i h v x‖ₑ : ℝ≥0∞) ^ 2 ≤
        ∫⁻ s in Set.Ioc (0 : ℝ) 1, H (x + (s * h) • e) := by
    intro x
    have hreal := sq_differenceQuotient_le_integral_sq_partialDeriv (d := d) hv i hh x
    have hLHS_eq :
        (‖differenceQuotient i h v x‖ₑ : ℝ≥0∞) ^ 2 =
          ENNReal.ofReal ((differenceQuotient i h v x) ^ 2) := by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
        sq_abs]
    have hgamma_cont : Continuous (fun s : ℝ => x + (s * h) • e) :=
      continuous_const.add
        ((continuous_id.mul continuous_const).smul continuous_const)
    have hreal_int_cont : Continuous (fun s : ℝ =>
        ((fderiv ℝ v (x + (s * h) • e)) e) ^ 2) :=
      ((h_partial_cont.comp hgamma_cont)).pow 2
    have hreal_int :
        Integrable (fun s : ℝ => ((fderiv ℝ v (x + (s * h) • e)) e) ^ 2)
          ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) :=
      hreal_int_cont.integrableOn_Ioc (a := 0) (b := 1)
    have hConvert :
        ENNReal.ofReal
            (∫ s in Set.Ioc (0 : ℝ) 1,
              ((fderiv ℝ v (x + (s * h) • e)) e) ^ 2) =
          ∫⁻ s in Set.Ioc (0 : ℝ) 1, H (x + (s * h) • e) := by
      rw [ofReal_integral_eq_lintegral_ofReal hreal_int
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
      refine lintegral_congr_ae ?_
      filter_upwards with s
      change ENNReal.ofReal (((fderiv ℝ v (x + (s * h) • e)) e) ^ 2) =
        (‖(fderiv ℝ v (x + (s * h) • e)) e‖ₑ : ℝ≥0∞) ^ 2
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
        sq_abs]
    rw [hLHS_eq, ← hConvert]
    exact ENNReal.ofReal_le_ofReal hreal
  have h_step12 :
      ∫⁻ x : E, (‖differenceQuotient i h v x‖ₑ : ℝ≥0∞) ^ 2 ∂(volume : Measure E) ≤
        ∫⁻ x : E,
          (∫⁻ s in Set.Ioc (0 : ℝ) 1, H (x + (s * h) • e))
          ∂(volume : Measure E) := by
    refine lintegral_mono ?_
    intro x; exact hpt x
  have hAEMeas_pair : AEMeasurable
      (Function.uncurry (fun (x : E) (s : ℝ) => H (x + (s * h) • e)))
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    refine Measurable.aemeasurable ?_
    have : Measurable (Function.uncurry
        (fun (x : E) (s : ℝ) => H (x + (s * h) • e))) := hPair_meas
    exact this
  have h_swap :
      ∫⁻ x : E,
          ∫⁻ s in Set.Ioc (0 : ℝ) 1, H (x + (s * h) • e) =
        ∫⁻ s in Set.Ioc (0 : ℝ) 1,
          ∫⁻ x : E, H (x + (s * h) • e) := by
    exact lintegral_lintegral_swap hPair_meas.aemeasurable
  have hTrans : ∀ s : ℝ,
      ∫⁻ x : E, H (x + (s * h) • e) ∂(volume : Measure E) =
        ∫⁻ y : E, H y ∂(volume : Measure E) := by
    intro s
    have hMP : MeasurePreserving
        (fun x : E => x + (s * h) • e) volume volume :=
      measurePreserving_add_right volume _
    exact hMP.lintegral_comp hH_meas
  have h_inner_eq :
      (fun s : ℝ => ∫⁻ x : E, H (x + (s * h) • e) ∂(volume : Measure E)) =
        fun _ => ∫⁻ y : E, H y ∂(volume : Measure E) := by
    funext s; exact hTrans s
  have hVol_unit : ((volume : Measure ℝ)) (Set.Ioc (0 : ℝ) 1) = 1 := by
    simp [Real.volume_Ioc]
  have h_lintegral_const :
      ∫⁻ s in Set.Ioc (0 : ℝ) 1,
        ∫⁻ x : E, H (x + (s * h) • e) ∂(volume : Measure E)
        ∂((volume : Measure ℝ)) = ∫⁻ y : E, H y ∂(volume : Measure E) := by
    rw [h_inner_eq]
    rw [lintegral_const]
    rw [Measure.restrict_apply MeasurableSet.univ]
    simp [hVol_unit]
  calc ∫⁻ x : E, (‖differenceQuotient i h v x‖ₑ : ℝ≥0∞) ^ 2 ∂(volume : Measure E)
      ≤ ∫⁻ x : E,
            (∫⁻ s in Set.Ioc (0 : ℝ) 1, H (x + (s * h) • e))
            ∂(volume : Measure E) := h_step12
    _ = ∫⁻ s in Set.Ioc (0 : ℝ) 1,
            ∫⁻ x : E, H (x + (s * h) • e)
            ∂(volume : Measure E)
          ∂((volume : Measure ℝ)) := h_swap
    _ = ∫⁻ y : E, H y ∂(volume : Measure E) := h_lintegral_const

omit [NeZero d] in
theorem eLpNorm_differenceQuotient_le_eLpNorm_partialDeriv
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin d) {h : ℝ} (hh : h ≠ 0) :
    eLpNorm (differenceQuotient i h v) 2 (volume : Measure E) ≤
      eLpNorm (fun y =>
        (fderiv ℝ v y) (EuclideanSpace.single i 1)) 2 (volume : Measure E) := by
  have h2_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h2_ne_zero h2_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal h2_ne_zero h2_ne_top]
  have h2_toReal : ((2 : ℝ≥0∞)).toReal = 2 := by
    show ENNReal.toReal 2 = 2
    rfl
  rw [h2_toReal]
  have h_pow_eq :
      ∀ a : ℝ≥0∞, a ^ (2 : ℝ) = a ^ (2 : ℕ) := by
    intro a
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.rpow_natCast]
  conv_lhs =>
    rw [show
        (∫⁻ x : E, (‖differenceQuotient i h v x‖ₑ : ℝ≥0∞) ^ (2 : ℝ)
          ∂(volume : Measure E)) =
          ∫⁻ x : E, (‖differenceQuotient i h v x‖ₑ : ℝ≥0∞) ^ (2 : ℕ)
          ∂(volume : Measure E) from by
        refine lintegral_congr_ae ?_
        filter_upwards with x using h_pow_eq _]
  conv_rhs =>
    rw [show
        (∫⁻ y : E, (‖(fderiv ℝ v y) (EuclideanSpace.single i 1)‖ₑ : ℝ≥0∞) ^
              (2 : ℝ)
            ∂(volume : Measure E)) =
          ∫⁻ y : E,
              (‖(fderiv ℝ v y) (EuclideanSpace.single i 1)‖ₑ : ℝ≥0∞) ^
                (2 : ℕ)
              ∂(volume : Measure E) from by
        refine lintegral_congr_ae ?_
        filter_upwards with y using h_pow_eq _]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  exact lintegral_enorm_sq_differenceQuotient_le_lintegral_enorm_sq_partialDeriv
    (d := d) hv i hh


end RadialPower.ProjectionBoundaryRegularity
