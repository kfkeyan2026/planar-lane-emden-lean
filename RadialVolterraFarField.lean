import RadialVolterraFluxBound
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Topology

namespace PlanarRadial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem radial_source_moments_integrable {f : ℝ → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hi : IntegrableOn (fun t => radialSourceWeight t*‖f t‖) (Ioi 0)) :
    IntegrableOn (fun t => t • f t) (Ioi 0) ∧
    IntegrableOn (fun t => (t*Real.log t) • f t) (Ioi 0) := by
  constructor
  · apply hi.mono' (measurable_id.aestronglyMeasurable.smul hf)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change ‖t • f t‖ ≤ radialSourceWeight t * ‖f t‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (le_of_lt ht)]
    exact mul_le_mul_of_nonneg_right radialSourceWeight_ge_self (norm_nonneg _)
  · apply hi.mono' (Real.continuous_mul_log.measurable.aestronglyMeasurable.smul hf)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change ‖(t * Real.log t) • f t‖ ≤ radialSourceWeight t * ‖f t‖
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by dsimp [radialSourceWeight]; exact le_add_of_nonneg_left (le_of_lt ht)) (norm_nonneg _)

theorem radial_volterra_far_field [CompleteSpace E] {z f : ℝ → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hi : IntegrableOn (fun t => radialSourceWeight t*‖f t‖) (Ioi 0))
    (hvolterra : ∀ r > 0, z r=z 0+∫ t in 0..r,(t*Real.log (r/t)) • f t)
    (hflux : ∀ r ≥ 0, r • deriv z r=∫ t in 0..r,t • f t) :
    let γ := ∫ t in Ioi 0,t • f t
    let η := z 0-∫ t in Ioi 0,(t*Real.log t) • f t
    Tendsto (fun r => r • deriv z r) atTop (𝓝 γ) ∧
    Tendsto (fun r => z r-Real.log r • γ-η) atTop (𝓝 0) := by
  let γ := ∫ t in Ioi 0,t • f t
  let J := ∫ t in Ioi 0,(t*Real.log t) • f t
  let η := z 0-J
  obtain ⟨hF,hJ⟩ := radial_source_moments_integrable hf hi
  constructor
  · apply (intervalIntegral_tendsto_integral_Ioi 0 hF tendsto_id).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    exact (hflux r hr).symm
  · change Tendsto (fun r => z r-Real.log r • γ-η) atTop (𝓝 0)
    have herr (r : ℝ) (hr : 1 ≤ r) :
        ‖z r-Real.log r • γ-η‖ ≤ ∫ t in Ioi r,radialSourceWeight t*‖f t‖ := by
      have hr0 : 0 < r := zero_lt_one.trans_le hr
      have hFi : IntervalIntegrable (fun t => t • f t) volume 0 r := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr0.le]
        exact hF.mono_set (fun t ht => ht.1)
      have hJi : IntervalIntegrable (fun t => (t*Real.log t) • f t) volume 0 r := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr0.le]
        exact hJ.mono_set (fun t ht => ht.1)
      have hFt := hF.mono_set (Ioi_subset_Ioi hr0.le)
      have hJt := hJ.mono_set (Ioi_subset_Ioi hr0.le)
      have hFsi : IntervalIntegrable (fun t => Real.log r • (t • f t)) volume 0 r := hFi.smul (Real.log r)
      have hFst : IntegrableOn (fun t => Real.log r • (t • f t)) (Ioi r) := hFt.smul (Real.log r)
      have hrepr : z r=z 0+(Real.log r • (∫ t in 0..r,t • f t)-
          ∫ t in 0..r,(t*Real.log t) • f t) := by
        rw [hvolterra r hr0]
        congr 1
        rw [←intervalIntegral.integral_smul,←intervalIntegral.integral_sub hFsi hJi]
        apply intervalIntegral.integral_congr_Ioo_of_le hr0.le
        intro t ht
        dsimp only
        rw [Real.log_div hr0.ne' ht.1.ne']
        module
      have hFeq : γ=(∫ t in 0..r,t • f t)+∫ t in Ioi r,t • f t :=
        (intervalIntegral.integral_interval_add_Ioi hF hFt).symm
      have hJeq : J=(∫ t in 0..r,(t*Real.log t) • f t)+∫ t in Ioi r,(t*Real.log t) • f t :=
        (intervalIntegral.integral_interval_add_Ioi hJ hJt).symm
      have hid : z r-Real.log r • γ-η =
          ∫ t in Ioi r,(t*(Real.log t-Real.log r)) • f t := by
        have he : (∫ t in Ioi r,(t*(Real.log t-Real.log r)) • f t) =
            (∫ t in Ioi r,(t*Real.log t) • f t)-Real.log r • (∫ t in Ioi r,t • f t) := by
          rw [←integral_smul,←integral_sub hJt hFst]
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun t => by module)
        rw [he,hrepr]
        dsimp only [η]
        rw [hFeq,hJeq]
        module
      rw [hid]
      apply (norm_integral_le_integral_norm _).trans
      have htailI : IntegrableOn (fun t => (t*(Real.log t-Real.log r)) • f t) (Ioi r) := by
        have h := hJt.sub hFst
        apply h.congr_fun _ measurableSet_Ioi
        intro t ht
        simp only [Pi.sub_apply]
        module
      apply integral_mono_ae htailI.norm (hi.mono_set (Ioi_subset_Ioi hr0.le))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := hr0.trans ht
      have hl : 0 ≤ Real.log r := Real.log_nonneg hr
      have hlt : Real.log r ≤ Real.log t := Real.log_le_log hr0 (le_of_lt ht)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht0.le (sub_nonneg.mpr hlt))]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have htl : t*Real.log t ≤ radialSourceWeight t := by
        dsimp [radialSourceWeight]
        linarith [le_abs_self (t*Real.log t)]
      nlinarith [mul_nonneg ht0.le hl]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Filter.Eventually.of_forall (fun r => norm_nonneg _))
      ((eventually_ge_atTop (1:ℝ)).mono fun r hr => herr r hr)
    exact tendsto_integral_Ioi_zero tendsto_id

end PlanarRadial

#print axioms PlanarRadial.radial_source_moments_integrable
#print axioms PlanarRadial.radial_volterra_far_field
