import PaperMorseBubbleLogMoment
import PaperMorseBubbleMass
import LinearTranslationGramIntegral
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace PlanarArxiv.GroundStateEnergy
open RadialShooting RadialPower.LinearInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

def scalarDilation (x:E):ℝ:=2+fderiv ℝ (fun y:E=>equalProfile ‖y‖) x x

theorem scalarDilation_formula (x:E):scalarDilation x=2-4*‖x‖^2/(8+‖x‖^2):=by
  rw [scalarDilation,scalar_bubble_derivative,real_inner_self_eq_norm_sq]
  ring

theorem scalarDilation_continuous:Continuous scalarDilation:=by
  have he:scalarDilation=(fun x:E=>2-4*‖x‖^2/(8+‖x‖^2)):=funext scalarDilation_formula
  rw [he]
  exact continuous_const.sub ((continuous_const.mul (continuous_norm.pow 2)).div
    (continuous_const.add (continuous_norm.pow 2)) (fun x=>by
      change (8+‖x‖^2:ℝ)≠0
      positivity))

theorem scalarDilation_bound (x:E):|scalarDilation x|≤2:=by
  rw [scalarDilation_formula]
  have hd:0<8+‖x‖^2:=by positivity
  rw [abs_le]
  constructor
  · have hq:4*‖x‖^2/(8+‖x‖^2)≤4:=(div_le_iff₀ hd).mpr (by nlinarith)
    linarith
  · have hq:0≤4*‖x‖^2/(8+‖x‖^2):=by positivity
    linarith

def scalarDilationMass:ℝ:=∫x:E,Real.exp (equalProfile ‖x‖)*(scalarDilation x)^2

theorem scalarDilationMass_integrable:
    Integrable (fun x:E=>Real.exp (equalProfile ‖x‖)*(scalarDilation x)^2):=by
  apply scalar_bubble_integrable_positive.1.mul_bdd (c:=4)
    (scalarDilation_continuous.pow 2).aestronglyMeasurable
  exact ae_of_all _ (fun x=>by
    change ‖(scalarDilation x)^2‖≤4
    rw [norm_pow,Real.norm_eq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (scalarDilation_bound x) 2).trans (by norm_num))

theorem scalarDilationMass_pos:0<scalarDilationMass:=by
  apply integral_pos_of_integrable_nonneg_nonzero
    (((continuous_iff_continuousAt.mpr (fun r=>(equalProfile_derivative r).continuousAt)).comp
      continuous_norm).rexp.mul (scalarDilation_continuous.pow 2))
    scalarDilationMass_integrable (fun x=>by
      change 0≤Real.exp (equalProfile ‖x‖)*(scalarDilation x)^2
      positivity) (x:=0)
  change Real.exp (equalProfile ‖(0:E)‖)*(scalarDilation 0)^2≠0
  simp only [scalarDilation,map_zero,add_zero,equalProfile,norm_zero,zero_pow (by decide : 2≠0),
    zero_div,add_zero,Real.log_one,mul_zero,Real.exp_zero,one_mul]
  norm_num

theorem scalar_dilation_translation_pair_zero (v:E):
    Integrable (fun x:E=>Real.exp (equalProfile ‖x‖)*scalarDilation x*
      fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v) ∧
    (∫x:E,Real.exp (equalProfile ‖x‖)*scalarDilation x*
      fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v)=0:=by
  have hd:Continuous (fun x:E=>fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v):=by
    simp_rw [scalar_bubble_derivative]
    exact (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
      (fun x=>by
        change (8+‖x‖^2:ℝ)≠0
        positivity)).mul (continuous_id.inner continuous_const)
  have hi:Integrable (fun x:E=>Real.exp (equalProfile ‖x‖)*scalarDilation x*
      fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v):=by
    apply (scalar_bubble_integrable_positive.1.mul_bdd scalarDilation_continuous.aestronglyMeasurable
      (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs] using scalarDilation_bound x))).mul_bdd
      hd.aestronglyMeasurable
    exact ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs] using scalar_bubble_derivative_bound x v)
  refine ⟨hi,?_⟩
  let F:E→ℝ:=fun x=>Real.exp (equalProfile ‖x‖)*scalarDilation x*
    fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v
  have hh:=MeasureTheory.integral_comp (LinearIsometryEquiv.neg ℝ:E ≃ₗᵢ[ℝ] E) F
  have he:∀x,F (-x)= -F x:=by
    intro x
    simp only [F,scalarDilation_formula,scalar_bubble_derivative,norm_neg,inner_neg_left,mul_neg]
  change (∫x:E,F (-x))=∫x:E,F x at hh
  simp_rw [he] at hh
  rw [integral_neg] at hh
  change (∫x:E,F x)=0
  linarith

theorem scalar_threshold_dilation_pairing (b:ℝ) (v:E):
    (∫x:E,Real.exp (equalProfile ‖x‖)*
      (b*scalarDilation x+fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v)*scalarDilation x)=
        b*scalarDilationMass:=by
  have ht:=scalar_dilation_translation_pair_zero v
  have he:(fun x:E=>Real.exp (equalProfile ‖x‖)*
      (b*scalarDilation x+fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v)*scalarDilation x)=
      fun x=>b*(Real.exp (equalProfile ‖x‖)*(scalarDilation x)^2)+
        Real.exp (equalProfile ‖x‖)*scalarDilation x*fderiv ℝ (fun y:E=>equalProfile ‖y‖) x v:=by
    funext x
    ring
  rw [he,integral_add (scalarDilationMass_integrable.const_mul b) ht.1,integral_const_mul,ht.2,add_zero]
  rfl

end PlanarArxiv.GroundStateEnergy
