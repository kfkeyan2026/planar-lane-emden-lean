import DiskEndpointInnerTailBound

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower
open scoped Topology
namespace DiskEndpointInner

theorem weighted_source_integrable {f : ℝ → ℝ} {C m : ℝ}
    (hm : 2 < m) (hC : 0 ≤ C) (hf : ContinuousOn f (Ici 0))
    (hf0 : ∀r≥0,0 ≤ f r) (hb : ∀r≥0,f r ≤ C*(1+r)^(-m)) :
    IntegrableOn (fun r => radialSourceWeight r*f r) (Ioi 0) := by
  apply (radial_source_decay_integrable hm hC).mono'
    (((radialSourceWeight_continuous.continuousOn.mul hf).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change ‖radialSourceWeight r*f r‖ ≤ radialSourceWeight r*(C*(1+r)^(-m))
  rw [Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (radialSourceWeight_nonneg hr.le) (hf0 r hr.le))]
  exact mul_le_mul_of_nonneg_left (hb r hr.le) (radialSourceWeight_nonneg hr.le)

theorem weighted_moment_integrable {f k : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hk : ContinuousOn k (Ici 0))
    (hf0 : ∀r≥0,0 ≤ f r)
    (hi : IntegrableOn (fun r => radialSourceWeight r*f r) (Ioi 0))
    (hkb : ∀r≥0,|k r| ≤ radialSourceWeight r) :
    IntegrableOn (fun r => k r*f r) (Ioi 0) := by
  apply hi.mono' (((hk.mul hf).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change ‖k r*f r‖ ≤ radialSourceWeight r*f r
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf0 r hr.le)]
  exact mul_le_mul_of_nonneg_right (hkb r hr.le) (hf0 r hr.le)

theorem weighted_moment_error {f g k : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hk : ContinuousOn k (Ici 0)) (hf0 : ∀r≥0,0 ≤ f r) (hg0 : ∀r≥0,0 ≤ g r)
    (hfi : IntegrableOn (fun r => radialSourceWeight r*f r) (Ioi 0))
    (hgi : IntegrableOn (fun r => radialSourceWeight r*g r) (Ioi 0))
    (hkb : ∀r≥0,|k r| ≤ radialSourceWeight r) :
    |(∫r in Ioi 0,k r*f r)-(∫r in Ioi 0,k r*g r)| ≤
      ∫r in Ioi 0,radialSourceWeight r*|f r-g r| := by
  have hif := weighted_moment_integrable hf hk hf0 hfi hkb
  have hig := weighted_moment_integrable hg hk hg0 hgi hkb
  have hie : IntegrableOn (fun r => radialSourceWeight r*|f r-g r|) (Ioi 0) := by
    apply (hfi.add hgi).mono'
      (((radialSourceWeight_continuous.continuousOn.mul (hf.sub hg).abs).mono
        Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change ‖radialSourceWeight r*|f r-g r|‖ ≤ radialSourceWeight r*f r+radialSourceWeight r*g r
    rw [Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (radialSourceWeight_nonneg hr.le) (abs_nonneg _))]
    have he : |f r-g r| ≤ f r+g r := by
      apply abs_le.mpr
      constructor <;> linarith [hf0 r hr.le,hg0 r hr.le]
    simpa only [mul_add] using mul_le_mul_of_nonneg_left he (radialSourceWeight_nonneg hr.le)
  rw [←integral_sub hif hig]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (hif.sub hig).abs hie
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change |k r*f r-k r*g r| ≤ radialSourceWeight r*|f r-g r|
  rw [←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (hkb r hr.le) (abs_nonneg _)

theorem weighted_moment_convergence {f : ℕ → ℝ → ℝ} {g k : ℝ → ℝ} {C m : ℝ}
    (hm : 2 < m) (hC : 0 ≤ C)
    (hf : ∀n,ContinuousOn (f n) (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hf0 : ∀n,∀r≥0,0 ≤ f n r) (hg0 : ∀r≥0,0 ≤ g r)
    (hfb : ∀ᶠ n in atTop,∀r≥0,f n r ≤ C*(1+r)^(-m))
    (hgb : ∀r≥0,g r ≤ C*(1+r)^(-m))
    (hloc : ∀R≥0,∀ε>0,∀ᶠ n in atTop,∀r∈Icc 0 R,|f n r-g r| ≤ ε)
    (hk : ContinuousOn k (Ici 0)) (hkb : ∀r≥0,|k r| ≤ radialSourceWeight r) :
    Tendsto (fun n => ∫r in Ioi 0,k r*f n r) atTop (𝓝 (∫r in Ioi 0,k r*g r)) := by
  have hw := weighted_source_convergence hm hC hf hg hf0 hg0 hfb hgb hloc
  have hgi := weighted_source_integrable hm hC hg hg0 hgb
  apply Metric.tendsto_atTop.2
  intro ε hε
  have he : ∀ᶠ n in atTop,
      dist (∫r in Ioi 0,k r*f n r) (∫r in Ioi 0,k r*g r) < ε := by
    filter_upwards [hfb,hw.eventually (gt_mem_nhds hε)] with n hfn hn
    rw [Real.dist_eq]
    exact (weighted_moment_error (hf n) hg hk (hf0 n) hg0
      (weighted_source_integrable hm hC (hf n) (hf0 n) hfn) hgi hkb).trans_lt hn
  exact eventually_atTop.1 he

theorem weighted_moment_bound {f k : ℝ → ℝ} {C m : ℝ}
    (hm : 2 < m) (hC : 0 ≤ C) (hf : ContinuousOn f (Ici 0))
    (hk : ContinuousOn k (Ici 0)) (hf0 : ∀r≥0,0 ≤ f r)
    (hb : ∀r≥0,f r ≤ C*(1+r)^(-m))
    (hkb : ∀r≥0,|k r| ≤ radialSourceWeight r) :
    |∫r in Ioi 0,k r*f r| ≤
      ∫r in Ioi 0,radialSourceWeight r*(C*(1+r)^(-m)) := by
  have hi := weighted_source_integrable hm hC hf hf0 hb
  have hki := weighted_moment_integrable hf hk hf0 hi hkb
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae hki.abs (radial_source_decay_integrable hm hC)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [abs_mul,abs_of_nonneg (hf0 r hr.le)]
  exact (mul_le_mul_of_nonneg_right (hkb r hr.le) (hf0 r hr.le)).trans
    (mul_le_mul_of_nonneg_left (hb r hr.le) (radialSourceWeight_nonneg hr.le))

end DiskEndpointInner

