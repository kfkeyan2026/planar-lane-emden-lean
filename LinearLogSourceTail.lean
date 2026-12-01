import LinearEntireSourcePower
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.ProjectedLinear

/-- A genuine superquadratic power tail supplies both the logarithmic source
integrability and the vanishing logarithmic boundary term. -/
theorem log_source_integrable_and_boundary {w : ℝ → ℝ} {d C : ℝ}
    (hw : ContinuousOn w (Ici 0)) (hd : 0 < d) (_hC : 0 < C)
    (htail : ∀ r ≥ 1,Real.exp (w r) ≤ C*r^(-2-d)) :
    IntegrableOn (fun r => (r*Real.log r)*Real.exp (w r)) (Ioi 0) ∧
      Tendsto (fun r => r^2*Real.log r*Real.exp (w r)) atTop (𝓝 0) := by
  have he : 0 < d/2 := half_pos hd
  have hbound (k : ℕ) (r : ℝ) (hr : 1 ≤ r) :
      r^k*Real.log r*Real.exp (w r) ≤ (C/(d/2))*r^((k:ℝ)-2-d/2) := by
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hlog := Real.log_le_rpow_div hr0.le he
    calc
      _ ≤ (r^k*(r^(d/2)/(d/2)))*(C*r^(-2-d)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlog (pow_nonneg hr0.le k))
          (htail r hr) (Real.exp_pos _).le (by positivity)
      _ = (C/(d/2))*(r^(k:ℝ)*r^(d/2)*r^(-2-d)) := by
        rw [Real.rpow_natCast]
        ring
      _ = _ := by
        rw [←Real.rpow_add hr0,←Real.rpow_add hr0]
        congr 2
        ring
  have hc : ContinuousOn (fun r => (r*Real.log r)*Real.exp (w r)) (Ici 0) :=
    Real.continuous_mul_log.continuousOn.mul (Real.continuous_exp.comp_continuousOn hw)
  have ho : (fun r => (r*Real.log r)*Real.exp (w r)) =O[atTop]
      (fun r : ℝ => r^(-1-d/2)) := by
    apply Asymptotics.IsBigO.of_bound (C/(d/2))
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hlog0 := Real.log_nonneg hr
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (r*Real.log r)*Real.exp (w r)),
      Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
    convert hbound 1 r hr using 1 <;> norm_num
  have hi := hc.locallyIntegrableOn measurableSet_Ici |>.integrableOn_of_isBigO_atTop ho
    (integrableAtFilter_rpow_atTop_iff.mpr (by linarith : -1-d/2 < -1))
  refine ⟨hi.mono_set Ioi_subset_Ici_self,?_⟩
  have hlim : Tendsto (fun r : ℝ => (C/(d/2))*r^(-(d/2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop he).const_mul (C/(d/2))
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    exact mul_nonneg (mul_nonneg (sq_nonneg r) (Real.log_nonneg hr)) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    simpa only [Nat.cast_ofNat,sub_self,zero_sub] using hbound 2 r hr

theorem actual_entire_log_source_inputs {s : ℝ} (sol : RadialShooting.Solution s)
    (hi : RadialShooting.FiniteMass sol) :
    (IntegrableOn (fun r => (r*Real.log r)*Real.exp (sol.u r)) (Ioi 0) ∧
      Tendsto (fun r => r^2*Real.log r*Real.exp (sol.u r)) atTop (𝓝 0)) ∧
    (IntegrableOn (fun r => (r*Real.log r)*Real.exp (sol.v r)) (Ioi 0) ∧
      Tendsto (fun r => r^2*Real.log r*Real.exp (sol.v r)) atTop (𝓝 0)) := by
  obtain ⟨d,C,hd,hC,hsource⟩ := LinearInverse.entire_source_superquadratic_decay sol hi
  exact ⟨log_source_integrable_and_boundary sol.equation_u.continuous hd hC
    (fun r hr => (le_add_of_nonneg_right (Real.exp_pos _).le).trans (hsource r hr)),
    log_source_integrable_and_boundary sol.equation_v.continuous hd hC
    (fun r hr => (le_add_of_nonneg_left (Real.exp_pos _).le).trans (hsource r hr))⟩

end RadialPower.ProjectedLinear
