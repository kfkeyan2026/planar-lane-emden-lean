import RadialVolterraBound
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Asymptotics

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology

namespace PlanarRadial

lemma radial_weights_power_bound {t δ : ℝ} (ht : 1 ≤ t) (hδ : 0 < δ) :
    radialSourceWeight t ≤ (1+1/δ)*t*t^δ ∧
    radialLogWeight t ≤ (1+Real.log 3+1/δ)*t^δ := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hpow : 1 ≤ t^δ := Real.one_le_rpow ht hδ.le
  have hlog : Real.log t ≤ t^δ/δ := Real.log_le_rpow_div ht0.le hδ
  have hlog0 := Real.log_nonneg ht
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  constructor
  · rw [radialSourceWeight_eq ht0.le,abs_of_nonneg hlog0]
    have h : 1+Real.log t ≤ (1+1/δ)*t^δ := by
      rw [add_mul,one_mul,one_div_mul_eq_div]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h ht0.le]
  · have hx : 0 < 2+t := by linarith
    have htop : Real.log (2+t) ≤ Real.log 3+Real.log t := by
      rw [←Real.log_mul (by norm_num : (3:ℝ)≠0) ht0.ne']
      exact Real.log_le_log hx (by linarith)
    have hm := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 1+Real.log 3 by linarith)
    dsimp [radialLogWeight]
    have hid : (1+Real.log 3+1/δ)*t^δ = (1+Real.log 3)*t^δ+t^δ/δ := by ring
    rw [hid]
    linarith

lemma radial_decay_kernel_continuousOn (m : ℝ) :
    ContinuousOn (fun t => radialSourceWeight t*radialLogWeight t*(1+t)^(-m)) (Ici 0) := by
  apply (radialSourceWeight_continuous.continuousOn.mul radialLogWeight_continuousOn).mul
  exact (continuousOn_const.add continuousOn_id).rpow_const (fun t ht => Or.inl (by
    change 0 ≤ t at ht
    dsimp
    linarith))

/-- Every coefficient with power decay m>2 has the integrable weighted
majorant needed for the global logarithmic Gronwall estimate. -/
theorem radial_decay_kernel_integrable {m : ℝ} (hm : 2 < m) :
    IntegrableOn (fun t => radialSourceWeight t*radialLogWeight t*(1+t)^(-m)) (Ioi 0) := by
  let δ := (m-2)/4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let A := 1+1/δ
  let B := 1+Real.log 3+1/δ
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by
    have h := Real.log_nonneg (show (1:ℝ)≤3 by norm_num)
    dsimp [B]
    positivity
  have ho : (fun t => radialSourceWeight t*radialLogWeight t*(1+t)^(-m)) =O[atTop]
      (fun t : ℝ => t^(1+2*δ-m)) := by
    apply Asymptotics.IsBigO.of_bound (A*B)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    have ht0 := zero_lt_one.trans_le ht
    have hp := radial_weights_power_bound ht hδ
    have hw0 := radialSourceWeight_nonneg ht0.le
    have hL0 := (radialLogWeight_pos ht0.le).le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg hw0 hL0)
      (Real.rpow_nonneg (by linarith) _)),Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
    have hbpow : (1+t)^(-m) ≤ t^(-m) :=
      Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith)
    calc
      _ ≤ ((A*t*t^δ)*(B*t^δ))*t^(-m) := by
        apply mul_le_mul (mul_le_mul hp.1 hp.2 hL0 (by positivity)) hbpow
          (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = (A*B)*(t^(1:ℝ)*t^δ*t^δ*t^(-m)) := by rw [Real.rpow_one]; ring
      _ = (A*B)*t^(1+2*δ-m) := by
        rw [←Real.rpow_add ht0,←Real.rpow_add ht0,←Real.rpow_add ht0]
        congr 2
        ring
  have hexp : 1+2*δ-m < -1 := by dsimp [δ]; linarith
  have hi := (radial_decay_kernel_continuousOn m).locallyIntegrableOn measurableSet_Ici
    |>.integrableOn_of_isBigO_atTop ho (integrableAtFilter_rpow_atTop_iff.mpr hexp)
  exact hi.mono_set Ioi_subset_Ici_self

theorem radial_decay_kernel_mul_integrable {m K : ℝ} (hm : 2 < m) :
    IntegrableOn (fun t => radialSourceWeight t*radialLogWeight t*(K*(1+t)^(-m))) (Ioi 0) := by
  have hi : IntegrableOn (fun t => K*(radialSourceWeight t*radialLogWeight t*(1+t)^(-m))) (Ioi 0) :=
    (radial_decay_kernel_integrable hm).const_mul K
  apply hi.congr_fun _ measurableSet_Ioi
  intro t ht
  ring

end PlanarRadial

#print axioms PlanarRadial.radial_decay_kernel_integrable
#print axioms PlanarRadial.radial_decay_kernel_mul_integrable
