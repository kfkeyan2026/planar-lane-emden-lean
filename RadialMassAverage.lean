import RadialC1Extension
import EndpointRadialBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

def massAverage (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r=0 then f 0/2 else radialMass f |r|/r^2

lemma massAverage_zero (f : ℝ → ℝ) : massAverage f 0=f 0/2 := by simp [massAverage]

lemma massAverage_pos {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    massAverage f r=radialMass f r/r^2 := by simp [massAverage,hr.ne',abs_of_pos hr]

theorem radialMass_quadratic_remainder {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {M : ℝ} (hb : ∀ t ≥ 0, |f t-f 0| ≤ M*t^2) {r : ℝ} (hr : 0 ≤ r) :
    |radialMass f r-f 0*r^2/2| ≤ M*r^4/4 := by
  have hfi : IntervalIntegrable (fun t => t*f t) volume 0 r := ((continuousOn_id.mul hf).mono
    (fun t (ht : t ∈ Icc 0 r) => ht.1)).intervalIntegrable_of_Icc hr
  have hci : IntervalIntegrable (fun t : ℝ => t*f 0) volume 0 r := by
    exact (continuous_id.mul continuous_const).intervalIntegrable _ _
  have he : radialMass f r-f 0*r^2/2 = ∫ t in 0..r,t*(f t-f 0) := by
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub hfi hci,intervalIntegral.integral_mul_const,integral_id]
    dsimp only [radialMass]
    ring
  rw [he]
  apply (intervalIntegral.abs_integral_le_integral_abs hr).trans
  have hleft : IntervalIntegrable (fun t => |t*(f t-f 0)|) volume 0 r :=
    (hfi.sub hci).abs.congr (by
      intro t _
      change |t*f t-t*f 0| = |t*(f t-f 0)|
      rw [mul_sub])
  have hright : IntervalIntegrable (fun t : ℝ => M*t^3) volume 0 r :=
    (continuous_const.mul (continuous_id.pow 3)).intervalIntegrable _ _
  have hh := intervalIntegral.integral_mono_on hr hleft hright (fun t ht => ?_)
  · rw [intervalIntegral.integral_const_mul,integral_pow] at hh
    norm_num at hh
    simpa only [abs_mul,mul_div_assoc] using hh
  · rw [abs_mul,abs_of_nonneg ht.1]
    have hh := mul_le_mul_of_nonneg_left (hb t ht.1) ht.1
    nlinarith

theorem massAverage_quadratic_remainder {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {M : ℝ} (hb : ∀ t ≥ 0, |f t-f 0| ≤ M*t^2) (r : ℝ) :
    |massAverage f r-f 0/2| ≤ M*r^2/4 := by
  by_cases hr : r=0
  · simp [hr,massAverage_zero]
  have hr2 : 0 < r^2 := sq_pos_of_ne_zero hr
  have he : massAverage f r-f 0/2=(radialMass f |r|-f 0*|r|^2/2)/r^2 := by
    rw [massAverage,if_neg hr,sq_abs]
    field_simp
  rw [he,abs_div,abs_of_pos hr2]
  apply (div_le_iff₀ hr2).mpr
  have hh := radialMass_quadratic_remainder hf hb (abs_nonneg r)
  have h4 : |r|^4=r^4 := by
    calc
      _ = (|r|^2)^2 := by ring
      _ = (r^2)^2 := by rw [sq_abs]
      _ = r^4 := by ring
  rw [h4] at hh
  convert! hh using 1
  ring

theorem massAverage_hasDerivAt_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {M : ℝ} (hb : ∀ t ≥ 0, |f t-f 0| ≤ M*t^2) :
    HasDerivAt (massAverage f) 0 0 := by
  apply hasDerivAt_of_quadratic_remainder (C:=M/4)
  intro r _
  simpa only [zero_add,mul_zero,sub_zero,massAverage_zero,div_mul_eq_mul_div] using
    massAverage_quadratic_remainder hf hb r

theorem massAverage_hasDerivAt_pos {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (massAverage f) ((f r-2*massAverage f r)/r) r := by
  have he : massAverage f =ᶠ[𝓝 r] (fun t => radialMass f t/t^2) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact massAverage_pos ht
  have hh := (mass_derivative_halfline hf hr).div ((hasDerivAt_id r).pow 2)
    (pow_ne_zero 2 hr.ne')
  apply HasDerivAt.congr_of_eventuallyEq (f:=fun t => radialMass f t/t^2) _ he
  convert! hh using 1
  rw [massAverage_pos hr]
  simp only [Pi.pow_apply,id_eq,radialMass]
  field_simp
  ring

end RadialShooting

#print axioms RadialShooting.radialMass_quadratic_remainder
#print axioms RadialShooting.massAverage_quadratic_remainder
#print axioms RadialShooting.massAverage_hasDerivAt_zero
#print axioms RadialShooting.massAverage_hasDerivAt_pos
