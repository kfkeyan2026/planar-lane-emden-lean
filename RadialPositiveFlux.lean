import RadialNonnegativeProperties

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace RadialShooting

theorem RegularEquation.flux_monotone {w dw f : ℝ → ℝ} (h : RegularEquation w dw f)
    (hf : ∀ t ≥ 0, 0 ≤ f t) : MonotoneOn (fun r => r*dw r) (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _) (continuousOn_id.mul h.continuous_slope)
  · intro r hr
    rw [interior_Ici] at hr
    exact (h.flux_derivative hr).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 0 ≤ deriv (fun t => t*dw t) r
    rw [(h.flux_derivative hr).deriv]
    exact mul_nonneg hr.le (hf r hr.le)

theorem RegularEquation.slope_pos_of_center {w dw f : ℝ → ℝ} (h : RegularEquation w dw f)
    (hf : ∀ t ≥ 0, 0 ≤ f t) (hf0 : 0<f 0) {r : ℝ} (hr : 0<r) : 0<dw r := by
  obtain ⟨δ,hδ,hlocal⟩ := Metric.continuousWithinAt_iff.mp
    (h.continuous_source 0 (by simp)) (f 0/2) (by positivity)
  let b := min r (δ/2)
  have hb : 0<b := lt_min hr (by positivity)
  have hbR : b≤r := min_le_left _ _
  have hd : 0<dw b := h.slope_pos hb (by
    intro t ht
    have htδ : t<δ := lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (by linarith))
    have htnear : dist t 0<δ := by simpa only [Real.dist_eq,sub_zero,abs_of_pos ht.1] using htδ
    have hh := hlocal ht.1.le htnear
    rw [Real.dist_eq] at hh
    have hlo := (abs_lt.mp hh).1
    linarith)
  have hm := h.flux_monotone hf hb.le hr.le hbR
  exact pos_of_mul_pos_right ((mul_pos hb hd).trans_le hm) hr.le

theorem RegularEquation.strictMono_of_center {w dw f : ℝ → ℝ} (h : RegularEquation w dw f)
    (hf : ∀ t ≥ 0, 0 ≤ f t) (hf0 : 0<f 0) : StrictMonoOn w (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) h.continuous
  intro r hr
  rw [interior_Ici] at hr
  rw [←h.slope_eq_deriv hr.le]
  exact h.slope_pos_of_center hf hf0 hr

theorem RegularEquation.tendsto_atTop_of_center {w dw f : ℝ → ℝ} (h : RegularEquation w dw f)
    (hf : ∀ t ≥ 0, 0 ≤ f t) (hf0 : 0<f 0) : Tendsto w atTop atTop := by
  have hd : 0<dw 1 := h.slope_pos_of_center hf hf0 (by norm_num)
  have hlim : Tendsto (fun r => w 1+dw 1*Real.log r) atTop atTop :=
    tendsto_atTop_add_const_left atTop (w 1) (Real.tendsto_log_atTop.const_mul_atTop hd)
  apply tendsto_atTop_mono' atTop _ hlim
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  simpa only [one_mul,div_one] using h.log_lower (fun t ht => hf t ht.le) (by norm_num) hr

end RadialShooting

#print axioms RadialShooting.RegularEquation.flux_monotone
#print axioms RadialShooting.RegularEquation.slope_pos_of_center
#print axioms RadialShooting.RegularEquation.strictMono_of_center
#print axioms RadialShooting.RegularEquation.tendsto_atTop_of_center
