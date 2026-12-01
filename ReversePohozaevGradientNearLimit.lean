import ReversePohozaevGradientFarLimit
import ReversePohozaevInverseBall

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace RadialPower.ReversePohozaev
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem newton_moving_ball_mass_tendsto {f : E → ℝ} (hf : Continuous f)
    (hi : Integrable f) (hn : ∀ y,0≤f y) :
    Tendsto (fun x : E => ∫ y in ball x (‖x‖/2), f y) (cocompact E) (𝓝 0) := by
  let : (cocompact E).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    infer_instance
  have h := tendsto_integral_filter_of_dominated_convergence
    (l:=cocompact E) (F:=fun x=>(ball x (‖x‖/2)).indicator f) (f:=fun _=>(0:ℝ)) f
    (Eventually.of_forall fun x=>(hf.measurable.indicator measurableSet_ball).aestronglyMeasurable)
    (Eventually.of_forall fun x=>ae_of_all _ fun y=>by
      by_cases hy : y∈ball x (‖x‖/2)
      · simp only [indicator_of_mem hy,Real.norm_of_nonneg (hn y),le_refl]
      · simp only [indicator_of_notMem hy,norm_zero]; exact hn y)
    hi (ae_of_all _ fun y=>by
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (2*‖y‖+1)] with x hx
      have hd : ‖x‖/2 ≤ ‖x-y‖ := by
        have hh := norm_sub_norm_le x y
        linarith [norm_nonneg y]
      have hy : y∉ball x (‖x‖/2) := by
        simpa only [mem_ball,dist_eq_norm,norm_sub_rev,not_lt] using hd
      exact (indicator_of_notMem hy _).symm)
  simpa only [integral_indicator measurableSet_ball,integral_zero] using h

theorem newton_near_decay_budget {b : ℝ} (hb : 2<b) :
    Tendsto (fun x : E => ‖x‖^2/(1+‖x‖/2)^b) (cocompact E) (𝓝 0) := by
  have ht : Tendsto (fun x : E => 1+‖x‖/2) (cocompact E) atTop :=
    tendsto_atTop_add_const_left _ (1:ℝ)
      (tendsto_norm_cocompact_atTop.atTop_div_const (by norm_num : (0:ℝ)<2))
  have hp : Tendsto (fun x : E => 4*(1+‖x‖/2)^(2-b)) (cocompact E) (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (by linarith : 0<b-2)).comp ht
    simpa only [neg_sub, mul_zero, Function.comp_def] using hh.const_mul 4
  apply squeeze_zero' (Eventually.of_forall fun x=>by positivity) _ hp
  exact Eventually.of_forall fun x=>by
    have hz : 0<1+‖x‖/2 := by positivity
    rw [Real.rpow_sub hz,Real.rpow_two,←mul_div_assoc]
    apply (div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos hz b)).2
    nlinarith [norm_nonneg x]

theorem newton_near_error_bound {f : E → ℝ} (hi : Integrable f)
    (hn : ∀ y,0≤f y) {A b C : ℝ} (hA : 0≤A) (hb : 0≤b) (hC : 0≤C)
    (hdec : ∀ y, f y≤A/(1+‖y‖)^b)
    (hball : ∀(x:E)(r:ℝ),0<r→IntegrableOn (fun y:E=>‖x-y‖⁻¹) (ball x r) ∧
      (∫y in ball x r,‖x-y‖⁻¹)≤C*r)
    {x : E} (hx : 0<‖x‖) :
    ‖∫y in ball x (‖x‖/2),newtonScaledError f x y‖ ≤
      C*A*(‖x‖^2/(1+‖x‖/2)^b) + ∫y in ball x (‖x‖/2), f y := by
  let M : ℝ := A/(1+‖x‖/2)^b
  have hM : 0≤M := by dsimp [M]; positivity
  obtain ⟨hki,hkb⟩ := hball x (‖x‖/2) (by linarith)
  have hfi : IntegrableOn f (ball x (‖x‖/2)) := hi.integrableOn
  have hbound : ∀y∈ball x (‖x‖/2),
      ‖newtonScaledError f x y‖≤(‖x‖*M)*‖x-y‖⁻¹+f y := by
    intro y hy
    have hd : ‖x-y‖<‖x‖/2 := by simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using hy
    have hyr : ‖x‖/2≤‖y‖ := by
      have hh := norm_sub_norm_le x y
      linarith
    have hfm : f y≤M := le_trans (hdec y) (by
      apply div_le_div_of_nonneg_left hA (by positivity)
      exact Real.rpow_le_rpow (by positivity) (by linarith) hb)
    rw [newtonScaledError,norm_smul,Real.norm_of_nonneg (hn y)]
    calc
      _ ≤ f y*(‖x‖*‖x-y‖⁻¹+1) :=
        mul_le_mul_of_nonneg_left (scaled_inverse_global_error hx) (hn y)
      _ ≤ (‖x‖*M)*‖x-y‖⁻¹+f y := by
        have hh := mul_le_mul_of_nonneg_right hfm (mul_nonneg hx.le (inv_nonneg.mpr (norm_nonneg (x-y))))
        nlinarith
  calc
    _ ≤ ∫y in ball x (‖x‖/2), (‖x‖*M)*‖x-y‖⁻¹+f y :=
      norm_integral_le_of_norm_le ((hki.const_mul _).add hfi)
        (by filter_upwards [ae_restrict_mem measurableSet_ball] with y hy; exact hbound y hy)
    _ = (‖x‖*M)*(∫y in ball x (‖x‖/2),‖x-y‖⁻¹)+
        ∫y in ball x (‖x‖/2),f y := by
      rw [integral_add (hki.const_mul _) hfi,integral_const_mul]
    _ ≤ (‖x‖*M)*(C*(‖x‖/2))+∫y in ball x (‖x‖/2),f y := by
      exact add_le_add (mul_le_mul_of_nonneg_left hkb (mul_nonneg hx.le hM)) le_rfl
    _ ≤ C*A*(‖x‖^2/(1+‖x‖/2)^b)+∫y in ball x (‖x‖/2),f y := by
      dsimp [M]
      have hnn : 0≤C*A*(‖x‖^2/(1+‖x‖/2)^b) := by positivity
      nlinarith [show (‖x‖*(A/(1+‖x‖/2)^b))*(C*(‖x‖/2)) =
        (C*A*(‖x‖^2/(1+‖x‖/2)^b))/2 by ring]

theorem newton_near_error_tendsto {f : E → ℝ} (hf : Continuous f)
    (hi : Integrable f) (hn : ∀y,0≤f y) {A b : ℝ} (hA : 0≤A) (hb : 2<b)
    (hdec : ∀y,f y≤A/(1+‖y‖)^b) :
    Tendsto (fun x:E=>∫y in ball x (‖x‖/2),newtonScaledError f x y)
      (cocompact E) (𝓝 0) := by
  obtain ⟨C,hC,hball⟩ := inverse_distance_ball_integral
  have ht := ((newton_near_decay_budget hb).const_mul (C*A)).add
    (newton_moving_ball_mass_tendsto hf hi hn)
  simp only [mul_zero,zero_add] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (0:ℝ)] with x hx
  exact newton_near_error_bound hi hn hA (by linarith) hC.le hdec hball hx

end RadialPower.ReversePohozaev




