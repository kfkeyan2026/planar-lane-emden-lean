import FiniteTailPowerKernel
import FiniteTailIntegralIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

theorem tail_source_log_integrable {f : ℝ → ℝ}
    (hi : IntegrableOn (fun t => t*f t) (Ioi 0))
    (hj : IntegrableOn (fun t => t*Real.log t*f t) (Ioi 0))
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t => t*Real.log (t/r)*f t) (Ioi r) := by
  have ht := (hj.mono_set (Ioi_subset_Ioi hr.le)).sub
    ((hi.mono_set (Ioi_subset_Ioi hr.le)).const_mul (Real.log r))
  apply ht.congr_fun _ measurableSet_Ioi
  intro t htt
  simp only [Pi.sub_apply]
  rw [Real.log_div (hr.trans htt).ne' hr.ne']
  ring

/-- Signed-source tail estimates. The constant depends only on the decay
exponent; the source coefficient D appears explicitly and R=1 is fixed. -/
theorem tail_source_power_bounds {m : ℝ} (hm : 2 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℝ), 0 ≤ D → ∀ f : ℝ → ℝ,
      IntegrableOn (fun t => t*f t) (Ioi 0) →
      IntegrableOn (fun t => t*Real.log t*f t) (Ioi 0) →
      (∀ t ≥ 1, |f t| ≤ D*t^(-m)) → ∀ r ≥ 1,
      IntegrableOn (fun t => |t*Real.log (t/r)*f t|) (Ioi r) ∧
      IntegrableOn (fun t => |t*f t|) (Ioi r) ∧
      |∫ t in Ioi r,t*Real.log (t/r)*f t| ≤ C*D*r^(2-m) ∧
      |∫ t in Ioi r,t*f t| ≤ C*D*r^(2-m) := by
  obtain ⟨L,hL,hlog⟩ := tail_log_power_integral_bound hm
  let C := L+1/(m-2)
  have hm2 : 0 < m-2 := by linarith
  have hC : 0 < C := add_pos hL (one_div_pos.mpr hm2)
  have hLC : L ≤ C := le_add_of_nonneg_right (one_div_nonneg.mpr hm2.le)
  have hMC : 1/(m-2) ≤ C := le_add_of_nonneg_left hL.le
  refine ⟨C,hC,?_⟩
  intro D hD f hi hj hbound r hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have htail := tail_source_log_integrable hi hj hr0
  have hmass := hi.mono_set (Ioi_subset_Ioi hr0.le)
  refine ⟨htail.abs,hmass.abs,?_,?_⟩
  · have hmaj := ((hlog r hr0).1).const_mul D
    have hn : |∫ t in Ioi r,t*Real.log (t/r)*f t| ≤
        ∫ t in Ioi r,D*(t*Real.log (t/r)*t^(-m)) := by
      rw [←Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le hmaj
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := hr0.trans ht
      have hlg : 0 ≤ Real.log (t/r) := Real.log_nonneg ((one_le_div hr0).mpr ht.le)
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg ht0.le hlg)]
      calc
        _ ≤ (t*Real.log (t/r))*(D*t^(-m)) :=
          mul_le_mul_of_nonneg_left (hbound t (hr.trans ht.le)) (mul_nonneg ht0.le hlg)
        _ = _ := by ring
    calc
      _ ≤ ∫ t in Ioi r,D*(t*Real.log (t/r)*t^(-m)) := hn
      _ = D*(∫ t in Ioi r,t*Real.log (t/r)*t^(-m)) := integral_const_mul _ _
      _ ≤ D*(L*r^(2-m)) := mul_le_mul_of_nonneg_left (hlog r hr0).2 hD
      _ ≤ C*D*r^(2-m) := by
        have hh := mul_le_mul_of_nonneg_right hLC (mul_nonneg hD (Real.rpow_nonneg hr0.le (2-m)))
        simpa only [mul_assoc,mul_comm,mul_left_comm] using hh
  · have he : 1-m < -1 := by linarith
    have hmaj : IntegrableOn (fun t : ℝ => D*t^(1-m)) (Ioi r) :=
      (integrableOn_Ioi_rpow_of_lt he hr0).const_mul D
    have hn : |∫ t in Ioi r,t*f t| ≤ ∫ t in Ioi r,D*t^(1-m) := by
      rw [←Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le hmaj
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := hr0.trans ht
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos ht0]
      calc
        _ ≤ t*(D*t^(-m)) := mul_le_mul_of_nonneg_left
          (hbound t (hr.trans ht.le)) ht0.le
        _ = D*t^(1-m) := by
          rw [show 1-m=1+(-m) by ring,Real.rpow_add ht0,Real.rpow_one]
          ring
    calc
      _ ≤ ∫ t in Ioi r,D*t^(1-m) := hn
      _ = D*(-r^(1-m+1)/(1-m+1)) := by
        rw [integral_const_mul,integral_Ioi_rpow_of_lt he hr0]
      _ = (1/(m-2))*D*r^(2-m) := by
        rw [show 1-m+1=2-m by ring]
        simp only [div_eq_mul_inv]
        rw [show (2-m)⁻¹ = -(m-2)⁻¹ by
          rw [show 2-m=-(m-2) by ring,inv_neg]]
        ring
      _ ≤ C*D*r^(2-m) := by
        have hh := mul_le_mul_of_nonneg_right hMC (mul_nonneg hD (Real.rpow_nonneg hr0.le (2-m)))
        simpa only [mul_assoc,mul_comm,mul_left_comm] using hh

/-- Actual value and actual radial-derivative tails with common constants.
The signed tail integrals retain explicit absolute integrability witnesses. -/
theorem regular_equation_uniform_power_tail {m : ℝ} (hm : 2 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℝ), 0 ≤ D → ∀ w dw f : ℝ → ℝ,
      RegularEquation w dw (fun r => -f r) → ContinuousOn f (Ici 0) →
      IntegrableOn (fun t => t*f t) (Ioi 0) →
      IntegrableOn (fun t => t*Real.log t*f t) (Ioi 0) →
      (∀ t ≥ 1, |f t| ≤ D*t^(-m)) → ∀ r ≥ 1,
      IntegrableOn (fun t => |t*Real.log (t/r)*f t|) (Ioi r) ∧
      IntegrableOn (fun t => |t*f t|) (Ioi r) ∧
      |w r+(∫ t in Ioi 0,t*f t)*Real.log r-
        (w 0+∫ t in Ioi 0,t*Real.log t*f t)| ≤ C*D*r^(2-m) ∧
      |deriv w r+(∫ t in Ioi 0,t*f t)/r| ≤ C*D*r^(1-m) := by
  obtain ⟨C,hC,hbound⟩ := tail_source_power_bounds hm
  refine ⟨C,hC,?_⟩
  intro D hD w dw f he hc hi hj hf r hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨hlog,hmass,hval,hder⟩ := hbound D hD f hi hj hf r hr
  refine ⟨hlog,hmass,?_,?_⟩
  · rw [he.tail_value_integral_identity hc hi hj hr0,abs_neg]
    exact hval
  · have hid := he.tail_derivative_integral_identity hi hr0
    have hid' : deriv w r+(∫ t in Ioi 0,t*f t)/r=(∫ t in Ioi r,t*f t)/r := by
      apply (eq_div_iff hr0.ne').mpr
      field_simp
      nlinarith [hid]
    rw [hid',abs_div,abs_of_pos hr0]
    calc
      _ ≤ (C*D*r^(2-m))/r := div_le_div_of_nonneg_right hder hr0.le
      _ = C*D*r^(1-m) := by
        rw [show 1-m=(2-m)-1 by ring,Real.rpow_sub_one hr0.ne']
        ring

end RadialShooting

#print axioms RadialShooting.tail_source_log_integrable
#print axioms RadialShooting.tail_source_power_bounds
#print axioms RadialShooting.regular_equation_uniform_power_tail
