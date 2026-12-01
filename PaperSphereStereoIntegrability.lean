import PaperSphereStereoDecay
import ResidualIntegralKernel
import LinearCoreLogPlane

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
namespace PlanarArxiv.MorseSphere
open OAI.CKSSphericalHarmonics RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

def stereoDensity (x:E) : ℝ := 4/(stereoDenom x)^2

theorem stereoDensity_pos (x:E) : 0<stereoDensity x := by
  dsimp only [stereoDensity]
  have hd:=stereoDenom_pos x
  positivity

theorem stereoDensity_continuous : Continuous stereoDensity :=
  continuous_const.div (stereoDenom_smooth.continuous.pow 2)
    (fun x=>pow_ne_zero 2 (stereoDenom_pos x).ne')

theorem stereoDensity_decay (x:E) :
    stereoDensity x≤16*(1+‖x‖)^(-(4:ℝ)) := by
  have hd:=stereoDenom_pos x
  have hr:0<1+‖x‖:=by positivity
  have hsq:(1+‖x‖)^2≤2*stereoDenom x:=by
    dsimp only [stereoDenom]
    nlinarith [sq_nonneg (‖x‖-1)]
  have hfour:(1+‖x‖)^4≤4*stereoDenom x^2:=by
    nlinarith [sq_nonneg ((1+‖x‖)^2-2*stereoDenom x)]
  rw [Real.rpow_neg hr.le]
  norm_num only [Real.rpow_ofNat]
  change 4/stereoDenom x^2≤16*((1+‖x‖)^4)⁻¹
  rw [←div_eq_mul_inv]
  exact (div_le_div_iff₀ (sq_pos_of_pos hd) (pow_pos hr 4)).mpr (by nlinarith)

theorem stereoDensity_integrable : Integrable stereoDensity := by
  apply ((RadialPower.Residual.integrable_decay 4 (by norm_num)).const_mul 16).mono'
    stereoDensity_continuous.aestronglyMeasurable
  exact Eventually.of_forall fun x=>by
    rw [Real.norm_of_nonneg (stereoDensity_pos x).le]
    exact stereoDensity_decay x

theorem stereoDensity_log_integrable :
    Integrable (fun x:E=>Real.log ‖x‖*stereoDensity x) := by
  apply ((core_log_plane_integrable (m:=4) (by norm_num)).const_mul 16).mono'
    ((Real.measurable_log.comp continuous_norm.measurable).aestronglyMeasurable.mul
      stereoDensity_continuous.aestronglyMeasurable)
  exact Eventually.of_forall fun x=>by
    change ‖Real.log ‖x‖*stereoDensity x‖≤16*coreLogDensity 4 ‖x‖
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (stereoDensity_pos x)]
    calc
      _≤|Real.log ‖x‖| * (16*(1+‖x‖)^(-(4:ℝ))):=
        mul_le_mul_of_nonneg_left (stereoDensity_decay x) (abs_nonneg _)
      _≤16*coreLogDensity 4 ‖x‖:=by
        dsimp only [coreLogDensity]
        have hh:0≤(1+‖x‖)^(-(4:ℝ)):=by positivity
        nlinarith

theorem stereo_polynomial_integrable (p:Poly) :
    Integrable (fun x:E=>stereoDensity x*stereoEval p x) :=
  stereoDensity_integrable.mul_bdd (stereoEval_smooth p).continuous.aestronglyMeasurable
    (Eventually.of_forall fun x=>by
      rw [stereoEval_sphere]
      exact (sphereEval p).norm_coe_le_norm _)

theorem stereo_polynomial_laplacian_integrable (p:Poly) :
    Integrable (Laplacian.laplacian (stereoEval p)) := by
  have he:Laplacian.laplacian (stereoEval p)=
      fun x=>stereoDensity x*stereoEval (angularLaplacian p) x:=by
    funext x
    exact stereoEval_laplacian p x
  rw [he]
  exact stereo_polynomial_integrable _

end PlanarArxiv.MorseSphere
