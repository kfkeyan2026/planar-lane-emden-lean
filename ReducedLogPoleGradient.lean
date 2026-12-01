import ReducedPoleLimit
import RadialLaplacian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
namespace RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem hasFDerivAt_log_norm_sub {ξ x : E} (hx : x≠ξ) :
    HasFDerivAt (fun y=>Real.log ‖y-ξ‖)
      ((‖x-ξ‖^2)⁻¹ • innerSL ℝ (x-ξ)) x := by
  have hx0 : x-ξ≠0 := sub_ne_zero.mpr hx
  have hn0 : ‖x-ξ‖≠0 := norm_ne_zero_iff.mpr hx0
  have hn : DifferentiableAt ℝ (fun y:E=>‖y‖) (x-ξ) :=
    (contDiffAt_norm ℝ hx0 : ContDiffAt ℝ 2 (fun y:E=>‖y‖) (x-ξ)).differentiableAt (by norm_num)
  have ht : HasFDerivAt (fun y:E=>y-ξ) (ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_id x).sub_const ξ
  have hlog := (hn.hasFDerivAt.comp x ht).log hn0
  simp only [Function.comp_def] at hlog
  have he : (‖x-ξ‖^2)⁻¹ • innerSL ℝ (x-ξ)=
      ‖x-ξ‖⁻¹ • ((fderiv ℝ (fun y:E=>‖y‖) (x-ξ)).comp (ContinuousLinearMap.id ℝ E)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply,innerSL_apply_apply,smul_eq_mul]
    rw [RadialLaplacian.fderiv_norm_apply hx0]
    field_simp
  rw [he]
  exact hlog

def logPolePotential (ξ : E) (c : ℝ) (h : E→ℝ) (x : E) : ℝ :=
  (-c/(2*Real.pi))*Real.log ‖x-ξ‖+h x

theorem logPolePotential_eq (ξ : E) (c : ℝ) (h : E→ℝ) (x : E) :
    logPolePotential ξ c h x=(c/(2*Real.pi))*Real.log (1/‖x-ξ‖)+h x := by
  simp only [logPolePotential,one_div,Real.log_inv]
  ring

theorem smoothGrad_logPolePotential {ξ x : E} {c : ℝ} {h : E→ℝ}
    (hx : x≠ξ) (hh : DifferentiableAt ℝ h x) :
    DeGiorgi.smoothGradField (logPolePotential ξ c h) x=
      ((-c/(2*Real.pi))*(‖x-ξ‖^2)⁻¹) • (x-ξ)+DeGiorgi.smoothGradField h x := by
  have hd := ((hasFDerivAt_log_norm_sub hx).const_mul (-c/(2*Real.pi))).add hh.hasFDerivAt
  have he : fderiv ℝ (logPolePotential ξ c h) x=
      (-c/(2*Real.pi)) • ((‖x-ξ‖^2)⁻¹ • innerSL ℝ (x-ξ))+fderiv ℝ h x := hd.fderiv
  ext i
  change fderiv ℝ (logPolePotential ξ c h) x (EuclideanSpace.single i 1)=_
  rw [he]
  simp [DeGiorgi.smoothGradField,EuclideanSpace.inner_single_right,smul_smul,mul_assoc]

theorem smoothGrad_logPolePotential_circle {ξ : E} {R c : ℝ} (hR : 0<R)
    {h : E→ℝ} {θ : ℝ} (hh : DifferentiableAt ℝ h (ξ+R • circleNormal θ)) :
    DeGiorgi.smoothGradField (logPolePotential ξ c h) (ξ+R • circleNormal θ)=
      (-c/(2*Real.pi*R)) • circleNormal θ+
        DeGiorgi.smoothGradField h (ξ+R • circleNormal θ) := by
  have hd : ‖ξ+R • circleNormal θ-ξ‖=R := circlePoint_dist ξ hR.le θ
  have hx : ξ+R • circleNormal θ≠ξ := by
    intro he
    rw [he,sub_self,norm_zero] at hd
    linarith
  rw [smoothGrad_logPolePotential hx hh,hd,add_sub_cancel_left,smul_smul]
  congr 2
  field_simp

theorem smoothGradField_continuousOn {Ω : Set E} (hΩ : IsOpen Ω) {h : E→ℝ}
    (hh : ContDiffOn ℝ 1 h Ω) : ContinuousOn (DeGiorgi.smoothGradField h) Ω := by
  have hD : ContinuousOn (fderiv ℝ h) Ω :=
    (hh.continuousOn_fderivWithin hΩ.uniqueDiffOn (by norm_num)).congr
      (fun x hx=>(fderivWithin_of_isOpen hΩ hx).symm)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2=>ℝ)).comp_continuousOn
    (continuousOn_pi.mpr (fun i=>hD.clm_apply continuousOn_const))

end RadialPower.ReducedEquations
