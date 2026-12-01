import DiskEndpointInnerMomentControl

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower
open scoped Topology
namespace DiskEndpointInner

theorem dominated_moment_convergence {f : ℕ → ℝ → ℝ} {g k : ℝ → ℝ} {C m : ℝ}
    (hm : 2 < m) (hC : 0 ≤ C)
    (hf : ∀ᶠn in atTop,ContinuousOn (f n) (Ici 0))
    (hf0 : ∀n,∀r≥0,0 ≤ f n r)
    (hfb : ∀ᶠn in atTop,∀r≥0,f n r ≤ C*(1+r)^(-m))
    (hlim : ∀r≥0,Tendsto (fun n => f n r) atTop (𝓝 (g r)))
    (hk : ContinuousOn k (Ici 0)) (hkb : ∀r≥0,|k r| ≤ radialSourceWeight r) :
    Tendsto (fun n => ∫r in Ioi 0,k r*f n r) atTop (𝓝 (∫r in Ioi 0,k r*g r)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun r => radialSourceWeight r*(C*(1+r)^(-m)))
  · filter_upwards [hf] with n hn
    exact ((hk.mul hn).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [hfb] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf0 n r hr.le)]
    exact (mul_le_mul_of_nonneg_right (hkb r hr.le) (hf0 n r hr.le)).trans
      (mul_le_mul_of_nonneg_left (hn r hr.le) (radialSourceWeight_nonneg hr.le))
  · exact radial_source_decay_integrable hm hC
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (hlim r hr.le).const_mul (k r)

theorem dominated_weighted_L1_convergence {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C m : ℝ}
    (hm : 2 < m) (hC : 0 ≤ C)
    (hf : ∀ᶠn in atTop,ContinuousOn (f n) (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hf0 : ∀n,∀r≥0,0 ≤ f n r)
    (hfb : ∀ᶠn in atTop,∀r≥0,f n r ≤ C*(1+r)^(-m))
    (hlim : ∀r≥0,Tendsto (fun n => f n r) atTop (𝓝 (g r))) :
    Tendsto (fun n => ∫r in Ioi 0,radialSourceWeight r*|f n r-g r|) atTop (𝓝 0) := by
  have hg0 (r : ℝ) (hr : 0 ≤ r) : 0 ≤ g r :=
    ge_of_tendsto (hlim r hr) (Eventually.of_forall fun n => hf0 n r hr)
  have hgb (r : ℝ) (hr : 0 ≤ r) : g r ≤ C*(1+r)^(-m) :=
    le_of_tendsto (hlim r hr) (hfb.mono fun _ hn => hn r hr)
  have hi := radial_source_decay_integrable hm (show 0 ≤ 2*C by positivity)
  have ht : Tendsto (fun n => ∫r in Ioi 0,radialSourceWeight r*|f n r-g r|)
      atTop (𝓝 (∫r : ℝ in Ioi 0,(0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun r => radialSourceWeight r*((2*C)*(1+r)^(-m)))
    · filter_upwards [hf] with n hn
      exact ((radialSourceWeight_continuous.continuousOn.mul (hn.sub hg).abs).mono
        Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [hfb] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Real.norm_eq_abs,abs_of_nonneg
        (mul_nonneg (radialSourceWeight_nonneg hr.le) (abs_nonneg _))]
      apply mul_le_mul_of_nonneg_left _ (radialSourceWeight_nonneg hr.le)
      apply abs_le.mpr
      constructor <;> nlinarith [hf0 n r hr.le,hg0 r hr.le,hn r hr.le,hgb r hr.le]
    · exact hi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      simpa only [sub_self,abs_zero,mul_zero] using
        ((hlim r hr.le).sub_const (g r)).abs.const_mul (radialSourceWeight r)
  simpa only [integral_zero] using ht

end DiskEndpointInner
