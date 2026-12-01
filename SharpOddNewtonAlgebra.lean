import SharpCompactFlatNewton

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis

theorem compact_continuous_log_integrable {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (z : ℂ) :
    Integrable (fun w=>f w*Real.log ‖z-w‖) := by
  exact (hc.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hf
    locallyIntegrable_log_norm_complex z).integrable

theorem compact_continuous_odd_log_integrable {f : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : Continuous f) (z : ℂ) :
    Integrable (fun w=>oddReflection f w*Real.log ‖z-w‖) := by
  have hi := compact_continuous_log_integrable hc hf z
  have hj := compact_continuous_log_integrable (hc.comp_homeomorph Complex.conjLIE.toHomeomorph)
    (hf.comp Complex.conjLIE.continuous) z
  have hU : MeasurableSet {w : ℂ | (0 : ℝ) < w.im} :=
    (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hL : MeasurableSet {w : ℂ | w.im < (0 : ℝ)} :=
    (isOpen_lt Complex.continuous_im continuous_const).measurableSet
  convert (hi.indicator hU).sub (hj.indicator hL) using 1
  funext w
  by_cases hp : 0<w.im <;> by_cases hn : w.im<0 <;>
    simp [oddReflection,Set.indicator,hp,hn,sub_mul,Function.comp_def]

theorem oddReflection_add_real (f g : ℂ → ℝ) : oddReflection (f+g)=oddReflection f+oddReflection g := by
  funext w
  by_cases hp : 0<w.im <;> by_cases hn : w.im<0 <;>
    simp [oddReflection,Set.indicator,hp,hn] <;> ring

theorem oddReflection_smul_real (a : ℝ) (f : ℂ → ℝ) : oddReflection (a • f)=a • oddReflection f := by
  funext w
  by_cases hp : 0<w.im <;> by_cases hn : w.im<0 <;>
    simp [oddReflection,Set.indicator,hp,hn,mul_sub]

theorem oddNewton_add {f g : ℂ → ℝ} (hcf : HasCompactSupport f) (hf : Continuous f)
    (hcg : HasCompactSupport g) (hg : Continuous g) :
    logarithmicPotential (oddReflection (f+g))=
      logarithmicPotential (oddReflection f)+logarithmicPotential (oddReflection g) := by
  funext z
  rw [oddReflection_add_real]
  simp only [logarithmicPotential,Pi.add_apply,add_mul]
  rw [integral_add (compact_continuous_odd_log_integrable hcf hf z)
    (compact_continuous_odd_log_integrable hcg hg z)]
  ring

theorem oddNewton_smul (a : ℝ) (f : ℂ → ℝ) :
    logarithmicPotential (oddReflection (a • f))=a • logarithmicPotential (oddReflection f) := by
  funext z
  rw [oddReflection_smul_real]
  simp only [logarithmicPotential,Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [integral_const_mul]
  ring

end RadialPower.SharpSchauder
