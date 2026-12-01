import ReversePohozaevGradientNearLimit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace RadialPower.ReversePohozaev
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem newtonInverseVector_integrable {f : E → ℝ} (hf : Continuous f)
    (hi : Integrable f) (x : E) :
    Integrable (fun y=>f y • newtonInverseVector (x-y)) := by
  simpa only [newtonInverseVector,smul_smul] using
    (planarRenormalizedPotential_hasFDerivAt hf hi x).1

theorem newtonScaledError_integrable {f : E → ℝ} (hf : Continuous f)
    (hi : Integrable f) (x : E) : Integrable (newtonScaledError f x) := by
  have h := ((newtonInverseVector_integrable hf hi x).sub
    (hi.smul_const (newtonInverseVector x))).smul ‖x‖
  convert! h using 1
  funext y
  change f y • (‖x‖ • (newtonInverseVector (x-y)-newtonInverseVector x)) =
    ‖x‖ • (f y • newtonInverseVector (x-y)-f y • newtonInverseVector x)
  rw [smul_comm,smul_sub]

theorem newtonScaledError_integral_identity {f : E → ℝ} (hf : Continuous f)
    (hi : Integrable f) (x : E) :
    (∫y,newtonScaledError f x y) =
      ‖x‖ • (∫y,(f y*(‖x-y‖^2)⁻¹) • (x-y)) -
        (∫y,f y) • (‖x‖⁻¹ • x) := by
  have hfun : newtonScaledError f x = fun y=>
      ‖x‖ • (f y • newtonInverseVector (x-y)-f y • newtonInverseVector x) := by
    ext y
    simp only [newtonScaledError,smul_sub]
    rw [smul_comm (f y) ‖x‖,smul_comm (f y) ‖x‖]
  rw [hfun,integral_smul,integral_sub (newtonInverseVector_integrable hf hi x)
    (hi.smul_const (newtonInverseVector x)),integral_smul_const,smul_sub]
  have he : ‖x‖ • newtonInverseVector x=‖x‖⁻¹ • x := by
    by_cases hx : x=0
    · simp [hx,newtonInverseVector]
    · unfold newtonInverseVector
      rw [smul_smul]
      congr 1
      field_simp
  rw [smul_comm ‖x‖ (∫y,f y),he]
  simp only [newtonInverseVector,smul_smul]

/-- Uniform in direction at spatial infinity, with a genuine density-decay
input and the actual full inverse-vector integral. -/
theorem newton_gradient_asymptotics {f : E → ℝ} (hf : Continuous f)
    (hi : Integrable f) (hn : ∀y,0≤f y) {A b : ℝ} (hA : 0≤A) (hb : 2<b)
    (hdec : ∀y,f y≤A/(1+‖y‖)^b) :
    Tendsto (fun x:E=> ‖x‖ • (∫y,(f y*(‖x-y‖^2)⁻¹) • (x-y)) -
      (∫y,f y) • (‖x‖⁻¹ • x)) (cocompact E) (𝓝 0) := by
  have h := (newton_near_error_tendsto hf hi hn hA hb hdec).add
    (newtonFarError_integral_tendsto hf hi hn)
  simp only [zero_add] at h
  apply h.congr
  intro x
  have he := integral_add_compl (s:=ball x (‖x‖/2)) measurableSet_ball
    (newtonScaledError_integrable hf hi x)
  rw [newtonFarError,integral_indicator measurableSet_ball.compl,he,
    newtonScaledError_integral_identity hf hi x]

theorem actual_poisson_gradient_asymptotics {u f : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hf : Continuous f) (hi : Integrable f)
    (hn : ∀x,0≤f x) (hP : ∀x,-Laplacian.laplacian u x=f x)
    (hei : Integrable (fun x=>Real.exp (u x)))
    {A b : ℝ} (hA : 0≤A) (hb : 2<b) (hdec : ∀y,f y≤A/(1+‖y‖)^b) :
    Tendsto (fun x:E=> ‖x‖ • DeGiorgi.smoothGradField u x +
      ((∫y,f y)/(2*Real.pi)) • (‖x‖⁻¹ • x)) (cocompact E) (𝓝 0) := by
  have h := (newton_gradient_asymptotics hf hi hn hA hb hdec).const_smul (-(2*Real.pi)⁻¹)
  simp only [smul_zero] at h
  apply h.congr
  intro x
  rw [actual_poisson_newton_gradient hu hf hi hn hP hei]
  simp only [smul_sub,smul_smul,div_eq_mul_inv]
  module

end RadialPower.ReversePohozaev

