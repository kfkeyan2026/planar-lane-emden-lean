import RadialComplexNonlinearMap
import Mathlib.Analysis.Normed.Group.Continuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

def positiveLogKernel (r t : ℝ) : ℝ := Real.log (max r t)-Real.log t

theorem positiveLogKernel_eq {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    positiveLogKernel r t=max (Real.log r-Real.log t) 0 := by
  by_cases h : r ≤ t
  · rw [positiveLogKernel,max_eq_right h,sub_self,max_eq_right]
    exact sub_nonpos.mpr (Real.log_le_log hr h)
  · have htr := le_of_not_ge h
    rw [positiveLogKernel,max_eq_left htr,max_eq_left]
    exact sub_nonneg.mpr (Real.log_le_log ht htr)

theorem positiveLogKernel_nonneg {r t : ℝ} (ht : 0 < t) :
    0 ≤ positiveLogKernel r t :=
  sub_nonneg.mpr (Real.log_le_log ht (le_max_right _ _))

theorem positiveLogKernel_difference {r t u : ℝ} (hr : 0 ≤ r)
    (ht : 0 < t) (hu : 0 < u) :
    |positiveLogKernel r t-positiveLogKernel r u| ≤ |Real.log t-Real.log u| := by
  rcases eq_or_lt_of_le hr with he | hp
  · rw [← he]
    simp [positiveLogKernel,max_eq_right ht.le,max_eq_right hu.le]
  · rw [positiveLogKernel_eq hp ht,positiveLogKernel_eq hp hu]
    have hh := abs_max_sub_max_le_abs (Real.log r-Real.log t) (Real.log r-Real.log u) 0
    convert! hh using 1
    rw [show Real.log r-Real.log t-(Real.log r-Real.log u) =
      -(Real.log t-Real.log u) by ring,abs_neg]

theorem positiveLogKernel_weight_bound {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    positiveLogKernel r t ≤ (1+|Real.log t|)*radialLogWeight r := by
  by_cases h : r ≤ t
  · rw [positiveLogKernel,max_eq_right h,sub_self]
    exact mul_nonneg (by positivity) (radialLogWeight_pos hr).le
  · have htr : t ≤ r := le_of_not_ge h
    have hrp : 0 < r := ht.trans_le htr
    have hh := (radial_log_kernel_bound hrp ⟨ht.le,htr⟩).2
    have hk := (div_le_iff₀ (radialLogWeight_pos hr)).mp hh
    rw [Real.log_div hrp.ne' ht.ne'] at hk
    rw [positiveLogKernel,max_eq_left htr]
    nlinarith

/-- The integration-variable kernel takes values in the actual complete
space of bounded continuous profiles, with the global ODE weight. -/
def ComplexPotentialData.positiveKernel (d : ComplexPotentialData) (t : Ioi (0:ℝ)) :
    LogProfileSpace := by
  refine BoundedContinuousFunction.ofNormedAddCommGroup
    (fun r : Ici (0:ℝ) => ((t.val*positiveLogKernel r t/globalLogWeight d.B r : ℝ):ℂ))
    ?_ (t.val*(1+|Real.log t|)) ?_
  · apply Complex.continuous_ofReal.comp
    apply Continuous.div
    · apply continuous_const.mul
      apply Continuous.sub _ continuous_const
      apply Continuous.log (continuous_subtype_val.max continuous_const)
      intro r
      exact (t.property.trans_le (le_max_right (r:ℝ) t)).ne'
    · exact (globalLogWeight_continuousOn d.B_continuous).comp_continuous
        continuous_subtype_val (fun r => r.property)
    · intro r
      exact (globalLogWeight_pos d.B r.property).ne'
  · intro r
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by
      exact div_nonneg (mul_nonneg t.property.le (positiveLogKernel_nonneg t.property))
        (globalLogWeight_pos d.B r.property).le)]
    apply (div_le_iff₀ (globalLogWeight_pos d.B r.property)).mpr
    have hh := (positiveLogKernel_weight_bound r.property t.property).trans
      (mul_le_mul_of_nonneg_left
        (globalLogWeight_comparable d.B_nonneg d.B_integrable r.property).1 (by positivity))
    nlinarith [mul_le_mul_of_nonneg_left hh t.property.le]

theorem ComplexPotentialData.positiveKernel_apply (d : ComplexPotentialData)
    (t : Ioi (0:ℝ)) (r : Ici (0:ℝ)) :
    d.positiveKernel t r=((t.val*positiveLogKernel r t/globalLogWeight d.B r:ℝ):ℂ) := rfl

theorem ComplexPotentialData.positiveKernel_norm (d : ComplexPotentialData)
    (t : Ioi (0:ℝ)) : ‖d.positiveKernel t‖ ≤ radialSourceWeight t := by
  apply (BoundedContinuousFunction.norm_le (radialSourceWeight_nonneg t.property.le)).mpr
  intro r
  have hh := BoundedContinuousFunction.norm_coe_le_norm (d.positiveKernel t) r
  have hb : ‖d.positiveKernel t r‖ ≤ t.val*(1+|Real.log t|) := by
    rw [d.positiveKernel_apply,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by
        exact div_nonneg (mul_nonneg t.property.le (positiveLogKernel_nonneg t.property))
          (globalLogWeight_pos d.B r.property).le)]
    apply (div_le_iff₀ (globalLogWeight_pos d.B r.property)).mpr
    have hh := (positiveLogKernel_weight_bound r.property t.property).trans
      (mul_le_mul_of_nonneg_left
        (globalLogWeight_comparable d.B_nonneg d.B_integrable r.property).1 (by positivity))
    nlinarith [mul_le_mul_of_nonneg_left hh t.property.le]
  simpa only [radialSourceWeight_eq t.property.le] using hb

theorem ComplexPotentialData.positiveKernel_difference_bound (d : ComplexPotentialData)
    (t u : Ioi (0:ℝ)) :
    ‖d.positiveKernel t-d.positiveKernel u‖ ≤
      |(t:ℝ)-u| *(1+|Real.log t|)+|(u:ℝ)| *|Real.log t-Real.log u| := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro r
  change ‖d.positiveKernel t r-d.positiveKernel u r‖ ≤ _
  rw [d.positiveKernel_apply,d.positiveKernel_apply,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,←sub_div,abs_div,
    abs_of_pos (globalLogWeight_pos d.B r.property)]
  apply (div_le_iff₀ (globalLogWeight_pos d.B r.property)).mpr
  have hW : 1 ≤ globalLogWeight d.B r :=
    (radialLogWeight_ge_one r.property).trans
      (globalLogWeight_comparable d.B_nonneg d.B_integrable r.property).1
  have hK := (positiveLogKernel_weight_bound r.property t.property).trans
    (mul_le_mul_of_nonneg_left
      (globalLogWeight_comparable d.B_nonneg d.B_integrable r.property).1 (by positivity))
  have hD := positiveLogKernel_difference r.property t.property u.property
  have he : (t:ℝ)*positiveLogKernel r t-(u:ℝ)*positiveLogKernel r u =
      ((t:ℝ)-u)*positiveLogKernel r t+(u:ℝ)*(positiveLogKernel r t-positiveLogKernel r u) := by ring
  rw [he]
  have hh := abs_add_le (((t:ℝ)-u)*positiveLogKernel r t)
    ((u:ℝ)*(positiveLogKernel r t-positiveLogKernel r u))
  rw [abs_mul,abs_mul,abs_of_nonneg (positiveLogKernel_nonneg t.property)] at hh
  have h1 := mul_le_mul_of_nonneg_left hK (abs_nonneg ((t:ℝ)-u))
  have h2 := mul_le_mul_of_nonneg_left hD (abs_nonneg (u:ℝ))
  have h3 := mul_le_mul_of_nonneg_left hW
    (mul_nonneg (abs_nonneg (u:ℝ)) (abs_nonneg (Real.log t-Real.log u)))
  nlinarith

theorem ComplexPotentialData.positiveKernel_continuous (d : ComplexPotentialData) :
    Continuous d.positiveKernel := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have hl : ContinuousAt (fun t : Ioi (0:ℝ) => Real.log (t:ℝ)) u :=
    Real.continuousAt_log u.property.ne' |>.comp continuous_subtype_val.continuousAt
  have hb : Tendsto (fun t : Ioi (0:ℝ) =>
      |(t:ℝ)-u| *(1+|Real.log t|)+|(u:ℝ)| *|Real.log t-Real.log u|) (𝓝 u) (𝓝 0) := by
    convert! (((continuous_subtype_val.continuousAt.sub continuousAt_const).abs.mul
      (continuousAt_const.add hl.abs)).add
      (continuousAt_const.mul (hl.sub continuousAt_const).abs)).tendsto using 1
    simp
  rw [ContinuousAt,←tendsto_sub_nhds_zero_iff]
  exact squeeze_zero_norm (fun t => d.positiveKernel_difference_bound t u) hb

end RadialShooting

#print axioms RadialShooting.ComplexPotentialData.positiveKernel_norm
#print axioms RadialShooting.ComplexPotentialData.positiveKernel_continuous
