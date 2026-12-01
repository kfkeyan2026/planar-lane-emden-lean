import PaperMorseLiouvilleSpectrum
import LinearActualDilationLogMoments
import LinearDilationRadialIdentity
import LinearEntireTesting

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace PlanarArxiv.GroundStateEnergy
open RadialShooting RadialPower.ProjectedLinear RadialPower.LinearInverse
open RadialPower.BoundedGap
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem scalar_bubble_derivative (x v:E) :
    fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v=
      (-4/(8+‖x‖^2))*inner ℝ x v := by
  rw [(radial_hasFDerivAt equalProfile_equation.derivative
    (by simp only [equalSlope,mul_zero,zero_pow (by decide : 2≠0),add_zero,zero_div]) x).fderiv]
  simp only [radialDerivative,smul_apply,smul_eq_mul,innerSL_apply_apply,equalSlope]
  by_cases hx:x=0
  · simp only [hx,norm_zero,mul_zero,zero_div,inner_zero_left]
  · field_simp [norm_ne_zero_iff.mpr hx]

theorem scalar_bubble_derivative_bound (x v:E) :
    |fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v|≤‖v‖ := by
  rw [scalar_bubble_derivative,abs_mul,abs_div]
  rw [abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4)]
  rw [abs_of_pos (by positivity : 0<8+‖x‖^2)]
  have hden : 0<8+‖x‖^2 := by positivity
  calc
    (4/(8+‖x‖^2))*|inner ℝ x v|≤(4/(8+‖x‖^2))*(‖x‖*‖v‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v) (by positivity)
    _≤‖v‖ := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hden).mpr
      have hh : 4*‖x‖≤8+‖x‖^2 := by nlinarith [sq_nonneg (‖x‖-2)]
      nlinarith [mul_le_mul_of_nonneg_right hh (norm_nonneg v)]

theorem scalar_bubble_translation_log_moment (v:E) :
    Integrable (fun x:E=>Real.log ‖x‖*Real.exp (equalProfile ‖x‖)*
      fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v) ∧
    (∫x:E,Real.log ‖x‖*Real.exp (equalProfile ‖x‖)*
      fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v)=0 := by
  have hb:Integrable (fun x:E=>Real.log ‖x‖*Real.exp (equalProfile ‖x‖)) := by
    apply (entire_plane_radial_integrable_iff (fun r=>Real.log r*Real.exp (equalProfile r))).mpr
    simpa only [equalSolution,mul_assoc] using
      (actual_entire_log_source_inputs equalSolution equalSolution_finite_mass).1.1
  have hdc:Continuous (fun x:E=>fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v) := by
    have he:(fun x:E=>fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v)=
        fun x=>(radialDerivative equalSlope x) v := by
      funext x
      rw [(radial_hasFDerivAt equalProfile_equation.derivative
        (by simp [equalSlope]) x).fderiv]
    rw [he]
    exact (radialDerivative_continuous equalProfile_equation.continuous_slope
      (by simp [equalSlope])).clm_apply continuous_const
  have hi:Integrable (fun x:E=>Real.log ‖x‖*Real.exp (equalProfile ‖x‖)*
      fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v) := by
    apply (hb.norm.mul_const ‖v‖).mono' (hb.aestronglyMeasurable.mul hdc.aestronglyMeasurable)
    exact ae_of_all _ (fun x=>by
      change ‖(Real.log ‖x‖*Real.exp (equalProfile ‖x‖))*
        fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v‖≤
          ‖Real.log ‖x‖*Real.exp (equalProfile ‖x‖)‖*‖v‖
      rw [norm_mul,Real.norm_eq_abs (fderiv ℝ _ x v)]
      exact mul_le_mul_of_nonneg_left (scalar_bubble_derivative_bound x v) (norm_nonneg _))
  refine ⟨hi,?_⟩
  let f:E→ℝ:=fun x=>Real.log ‖x‖*Real.exp (equalProfile ‖x‖)*
    fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v
  have hh:=MeasureTheory.integral_comp (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) f
  have ho(x:E):f (-x)= -f x := by
    dsimp only [f]
    rw [scalar_bubble_derivative,scalar_bubble_derivative]
    simp only [norm_neg,inner_neg_left,mul_neg]
  change (∫x:E,f (-x))=∫x:E,f x at hh
  simp_rw [ho] at hh
  rw [integral_neg] at hh
  change (∫x:E,f x)=0
  linarith

/-- The logarithmic source moment of a genuine threshold bubble detects
only its dilation coefficient; all translation components integrate to zero. -/
theorem scalar_bubble_kernel_log_moment (b:ℝ) (v:E) :
    Integrable (fun x:E=>Real.log ‖x‖*Real.exp (equalProfile ‖x‖)*
      (b*(2+fderiv ℝ (fun y:E=>equalProfile ‖y‖) x x)+
        fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v)) ∧
    (∫x:E,Real.log ‖x‖*Real.exp (equalProfile ‖x‖)*
      (b*(2+fderiv ℝ (fun y:E=>equalProfile ‖y‖) x x)+
        fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v))= -8*Real.pi*b := by
  have hd:=(actual_plane_dilation_log_moments equalSolution equalSolution_finite_mass).1
  simp only [equalSolution,equal_profile_mass] at hd
  have hpoint(x:E):fderiv ℝ (fun y:E=>equalProfile ‖y‖) x x=‖x‖*equalSlope ‖x‖:=
    radial_euler_value equalProfile_equation (by simp [equalSlope]) x
  simp_rw [←hpoint] at hd
  have ht:=scalar_bubble_translation_log_moment v
  have he:(fun x:E=>Real.log ‖x‖*Real.exp (equalProfile ‖x‖)*
      (b*(2+fderiv ℝ (fun y:E=>equalProfile ‖y‖) x x)+
        fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v))=
      fun x=>b*(Real.log ‖x‖*Real.exp (equalProfile ‖x‖)*
        (2+fderiv ℝ (fun y:E=>equalProfile ‖y‖) x x))+
        Real.log ‖x‖*Real.exp (equalProfile ‖x‖)*fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v := by
    funext x
    ring
  rw [he]
  refine ⟨(hd.1.const_mul b).add ht.1,?_⟩
  rw [integral_add (hd.1.const_mul b) ht.1,integral_const_mul,hd.2,ht.2]
  ring

end PlanarArxiv.GroundStateEnergy
