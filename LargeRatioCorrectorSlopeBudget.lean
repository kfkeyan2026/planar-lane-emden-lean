import LargeRatioCorrectorTailBudget
import LargeRatioCorrectorLogarithmic

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

theorem derivative_bound_of_integrable_majorant {z g m : ℝ → ℝ}
    (hz : ∀t ≥ 0,HasDerivAt z (g t) t) (hgc : ContinuousOn g (Ici 0))
    (hmi : IntegrableOn m (Ioi 0)) (hmn : ∀t>0,0 ≤ m t)
    (hgm : ∀t>0,|g t| ≤ m t) {t:ℝ} (ht:0 ≤ t) :
    |z t| ≤ |z 0|+(∫s in Ioi (0:ℝ),m s) := by
  have hgc' := hgc.mono (show Icc 0 t ⊆ Ici 0 from fun _ hs => hs.1)
  have hgi : IntervalIntegrable g volume 0 t :=
    (hgc'.intervalIntegrable_of_Icc ht)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hz s (by rw [uIcc_of_le ht] at hs;exact hs.1)) hgi
  have hgia : IntegrableOn (fun s => |g s|) (Ioc 0 t) :=
    (hgc'.abs.integrableOn_Icc (μ:=volume)).mono_set Ioc_subset_Icc_self
  have hmi' := hmi.mono_set (show Ioc 0 t ⊆ Ioi 0 from fun _ hs => hs.1)
  have hbound : |∫s in 0..t,g s| ≤ ∫s in Ioi (0:ℝ),m s := by
    rw [intervalIntegral.integral_of_le ht]
    calc
      _ ≤ ∫s in Ioc 0 t,|g s| := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g
      _ ≤ ∫s in Ioc 0 t,m s := by
        apply integral_mono_ae hgia hmi'
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hgm s hs.1
      _ ≤ ∫s in Ioi (0:ℝ),m s := by
        apply setIntegral_mono_set hmi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          exact hmn s hs
        · exact Filter.Eventually.of_forall (fun _ hs => hs.1)
  have hh := abs_add_le (z 0) (z t-z 0)
  rw [add_sub_cancel] at hh
  rw [he] at hbound
  linarith

theorem exponential_corrector_majorant_integrable (A B:ℝ) :
    IntegrableOn (fun t:ℝ => A*(Real.exp (-2*t)*(1+t)^4)+B*Real.exp (-t)) (Ioi 0) := by
  have hi : IntegrableOn (fun t:ℝ => Real.exp (-t)) (Ioi 0) := by
    simpa only [Real.rpow_zero,one_mul,Real.rpow_one,neg_one_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s:=0) (p:=1) (b:=1)
        (by norm_num) (by norm_num) (by norm_num))
  exact (exponential_fourth_moment_integrable.const_mul A).add (hi.const_mul B)

end RadialShooting.LargeRatioCorrector
