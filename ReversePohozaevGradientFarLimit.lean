import ReversePohozaevInverseKernelGeometry
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace RadialPower.ReversePohozaev
local notation "E" => EuclideanSpace ℝ (Fin 2)

def newtonScaledError (f : E → ℝ) (x y : E) : E :=
  f y • (‖x‖ • (newtonInverseVector (x-y)-newtonInverseVector x))

def newtonFarError (f : E → ℝ) (x : E) : E → E :=
  (ball x (‖x‖/2))ᶜ.indicator (newtonScaledError f x)

theorem newtonScaledError_measurable {f : E → ℝ} (hf : Continuous f) (x : E) :
    Measurable (newtonScaledError f x) := by
  unfold newtonScaledError newtonInverseVector
  fun_prop

theorem newtonFarError_measurable {f : E → ℝ} (hf : Continuous f) (x : E) :
    Measurable (newtonFarError f x) :=
  (newtonScaledError_measurable hf x).indicator measurableSet_ball.compl

theorem newtonFarError_bound {f : E → ℝ} (hn : ∀ y, 0 ≤ f y) (x y : E) :
    ‖newtonFarError f x y‖ ≤ 3*f y := by
  by_cases hx : x=0
  · subst x
    simp [newtonFarError,newtonScaledError,hn y]
  by_cases hy : y∈(ball x (‖x‖/2))ᶜ
  · rw [newtonFarError,indicator_of_mem hy,newtonScaledError,norm_smul,
      Real.norm_of_nonneg (hn y)]
    have hd : ‖x‖/2 ≤ ‖x-y‖ := by
      simpa only [mem_compl_iff,mem_ball,dist_eq_norm,norm_sub_rev,not_lt] using hy
    simpa only [mul_comm (f y) 3] using
      mul_le_mul_of_nonneg_left (scaled_inverse_far_error (norm_pos_iff.mpr hx) hd) (hn y)
  · simp only [newtonFarError,indicator_of_notMem hy,norm_zero]
    exact mul_nonneg (by norm_num) (hn y)

theorem newtonScaledError_pointwise_tendsto {f : E → ℝ} (y : E) :
    Tendsto (fun x : E => newtonScaledError f x y) (cocompact E) (𝓝 0) := by
  have ht : Tendsto (fun x : E => ‖f y‖*(2*‖y‖)*‖x‖⁻¹)
      (cocompact E) (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (show Tendsto (fun x : E => ‖x‖) (cocompact E) atTop from tendsto_norm_cocompact_atTop)).const_mul (‖f y‖*(2*‖y‖))
  apply squeeze_zero_norm' _ ht
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (2*‖y‖+1)] with x hx
  have hx0 : 0<‖x‖ := by linarith [norm_nonneg y]
  have hy : ‖y‖≤‖x‖/2 := by linarith [norm_nonneg y]
  rw [newtonScaledError,norm_smul]
  calc
    _ ≤ ‖f y‖*(2*‖y‖/‖x‖) :=
      mul_le_mul_of_nonneg_left (scaled_inverse_inner_error hx0 hy) (norm_nonneg _)
    _ = _ := by ring

theorem newtonFarError_pointwise_tendsto {f : E → ℝ} (y : E) :
    Tendsto (fun x : E => newtonFarError f x y) (cocompact E) (𝓝 0) := by
  apply (newtonScaledError_pointwise_tendsto (f:=f) y).congr'
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (2*‖y‖+1)] with x hx
  have hd : ‖x‖/2 ≤ ‖x-y‖ := by
    have hh := norm_sub_norm_le x y
    linarith [norm_nonneg y]
  have hy : y∈(ball x (‖x‖/2))ᶜ := by
    simpa only [mem_compl_iff,mem_ball,dist_eq_norm,norm_sub_rev,not_lt] using hd
  exact (indicator_of_mem hy _).symm

theorem newtonFarError_integrable {f : E → ℝ} (hf : Continuous f)
    (hi : Integrable f) (hn : ∀ y,0≤f y) (x : E) :
    Integrable (newtonFarError f x) :=
  (hi.const_mul 3).mono' (newtonFarError_measurable hf x).aestronglyMeasurable
    (ae_of_all _ (newtonFarError_bound hn x))

theorem newtonFarError_integral_tendsto {f : E → ℝ} (hf : Continuous f)
    (hi : Integrable f) (hn : ∀ y,0≤f y) :
    Tendsto (fun x : E => ∫ y, newtonFarError f x y) (cocompact E) (𝓝 0) := by
  let : (cocompact E).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    infer_instance
  have h := tendsto_integral_filter_of_dominated_convergence
    (l:=cocompact E) (F:=fun x y=>newtonFarError f x y) (f:=fun _=> (0:E))
    (fun y=>3*f y)
    (Eventually.of_forall fun x=>(newtonFarError_measurable hf x).aestronglyMeasurable)
    (Eventually.of_forall fun x=>ae_of_all _ (newtonFarError_bound hn x))
    (hi.const_mul 3) (ae_of_all _ (newtonFarError_pointwise_tendsto (f:=f)))
  simpa using h

end RadialPower.ReversePohozaev


