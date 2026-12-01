import RadialMassAverageC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

theorem radialMass_difference_bound {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    {H r : ℝ} (hr : 0 ≤ r) (hb : ∀ t ∈ Icc 0 r, |f t-g t| ≤ H) :
    |radialMass f r-radialMass g r| ≤ H*r^2/2 := by
  have hfi : IntervalIntegrable (fun t => t*f t) volume 0 r :=
    ((continuousOn_id.mul hf).mono (fun t ht => ht.1)).intervalIntegrable_of_Icc hr
  have hgi : IntervalIntegrable (fun t => t*g t) volume 0 r :=
    ((continuousOn_id.mul hg).mono (fun t ht => ht.1)).intervalIntegrable_of_Icc hr
  have hci : IntervalIntegrable (fun t : ℝ => H*t) volume 0 r :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  unfold radialMass
  rw [←intervalIntegral.integral_sub hfi hgi]
  apply (intervalIntegral.abs_integral_le_integral_abs hr).trans
  have hh := intervalIntegral.integral_mono_on hr (hfi.sub hgi).abs hci (fun t ht => ?_)
  · rw [intervalIntegral.integral_const_mul,integral_id] at hh
    convert! hh using 1
    ring
  · change |t*f t-t*g t| ≤ H*t
    rw [←mul_sub,abs_mul,abs_of_nonneg ht.1]
    nlinarith [mul_le_mul_of_nonneg_left (hb t ht) ht.1]

theorem massAverage_difference_bound {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    {H R r : ℝ} (hR : 0 ≤ R) (hr : r ∈ Icc 0 R)
    (hb : ∀ t ∈ Icc 0 R, |f t-g t| ≤ H) :
    |massAverage f r-massAverage g r| ≤ H/2 := by
  by_cases hz : r=0
  · subst r
    rw [massAverage_zero,massAverage_zero,←sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (hb 0 ⟨le_rfl,hR⟩) (by norm_num)
  have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hz)
  rw [massAverage_pos hrp,massAverage_pos hrp,←sub_div,abs_div,abs_of_pos (sq_pos_of_pos hrp)]
  apply (div_le_iff₀ (sq_pos_of_pos hrp)).mpr
  have hh := radialMass_difference_bound hf hg hr.1 (fun t ht => hb t ⟨ht.1,ht.2.trans hr.2⟩)
  convert! hh using 1
  ring

theorem massAverageSlope_difference_bound {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    {H R r : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R) (hr : r ∈ Icc 0 R)
    (hb : ∀ t ∈ Icc 0 R, |f t-g t| ≤ H) :
    |massAverageSlope f r-massAverageSlope g r| * r ≤ 2*H := by
  by_cases hz : r=0
  · simp [hz,hH]
  have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hz)
  have he : massAverageSlope f r-massAverageSlope g r =
      ((f r-g r)-2*(massAverage f r-massAverage g r))/r := by
    simp only [massAverageSlope,if_neg hz]
    ring
  rw [he,abs_div,abs_of_pos hrp,div_mul_cancel₀ _ hrp.ne']
  have hh : |(f r-g r)-2*(massAverage f r-massAverage g r)| ≤
      |f r-g r|+2*|massAverage f r-massAverage g r| := by
    simpa only [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] using
      abs_sub_le (f r-g r) 0 (2*(massAverage f r-massAverage g r))
  nlinarith [massAverage_difference_bound hf hg hR hr hb,hb r hr]

end RadialShooting

#print axioms RadialShooting.radialMass_difference_bound
#print axioms RadialShooting.massAverage_difference_bound
#print axioms RadialShooting.massAverageSlope_difference_bound
