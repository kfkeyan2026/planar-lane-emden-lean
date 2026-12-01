import RadialDecayKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

namespace RadialShooting

theorem tail_log_power_pointwise {r t ε m : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hε : 0 < ε) :
    t*Real.log (t/r)*t^(-m) ≤ (1/(ε*r^ε))*t^(1+ε-m) := by
  have hh := Real.log_le_rpow_div (div_nonneg ht.le hr.le) hε
  calc
    _ ≤ t*((t/r)^ε/ε)*t^(-m) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh ht.le)
        (Real.rpow_nonneg ht.le _)
    _ = (1/(ε*r^ε))*t^(1+ε-m) := by
      rw [Real.div_rpow ht.le hr.le]
      rw [show 1+ε-m=(1+ε)+(-m) by ring,Real.rpow_add ht,
        Real.rpow_add ht,Real.rpow_one]
      ring

theorem tail_log_power_integral_bound {m : ℝ} (hm : 2 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0,
      IntegrableOn (fun t => t*Real.log (t/r)*t^(-m)) (Ioi r) ∧
      (∫ t in Ioi r,t*Real.log (t/r)*t^(-m)) ≤ C*r^(2-m) := by
  let ε := (m-2)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hexp : 1+ε-m < -1 := by dsimp [ε]; linarith
  refine ⟨1/ε^2,by positivity,?_⟩
  intro r hr
  let A := 1/(ε*r^ε)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hmajor : IntegrableOn (fun t => A*t^(1+ε-m)) (Ioi r) :=
    (integrableOn_Ioi_rpow_of_lt hexp hr).const_mul A
  have hnonneg (t : ℝ) (ht : t ∈ Ioi r) : 0 ≤ t*Real.log (t/r)*t^(-m) := by
    have ht0 : 0 < t := hr.trans ht
    have hlog : 0 ≤ Real.log (t/r) := Real.log_nonneg ((one_le_div hr).mpr ht.le)
    exact mul_nonneg (mul_nonneg ht0.le hlog) (Real.rpow_nonneg ht0.le _)
  have hcont : ContinuousOn (fun t => t*Real.log (t/r)*t^(-m)) (Ioi r) := by
    apply (continuousOn_id.mul ((continuousOn_id.div_const r).log ?_)).mul
      (continuousOn_id.rpow_const (fun t ht => Or.inl (hr.trans ht).ne'))
    intro t ht
    exact ne_of_gt (div_pos (hr.trans ht) hr)
  have hi : IntegrableOn (fun t => t*Real.log (t/r)*t^(-m)) (Ioi r) := by
    apply hmajor.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (hnonneg t ht)]
    exact tail_log_power_pointwise hr (hr.trans ht) hε
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ t in Ioi r,A*t^(1+ε-m) := by
      apply integral_mono_ae hi hmajor
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact tail_log_power_pointwise hr (hr.trans ht) hε
    _ = A*(-r^(1+ε-m+1)/(1+ε-m+1)) := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt hexp hr]
    _ = (1/ε^2)*r^(2-m) := by
      have he : 1+ε-m+1 = -ε := by dsimp [ε]; ring
      have hm' : 2-m = -ε+-ε := by dsimp [ε]; ring
      rw [he,hm',Real.rpow_add hr]
      rw [Real.rpow_neg hr.le]
      dsimp [A]
      ring

end RadialShooting

#print axioms RadialShooting.tail_log_power_pointwise
#print axioms RadialShooting.tail_log_power_integral_bound
