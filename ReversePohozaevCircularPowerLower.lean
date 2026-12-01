import ReversePohozaevCircularJensen
import ReversePohozaevMeanLower

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set MeasureTheory Metric
namespace RadialPower.ReversePohozaev
open RadialPower.ReducedEquations RadialPower.ProjectedLinear
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- If the actual Poisson source mass were at most 4pi, Jensen and the
true mean derivative force the exponential angular mass above c/R. -/
theorem actual_circular_mass_lower_of_small_source {u f : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (heq : ∀ x, -Laplacian.laplacian u x = f x)
    (hf : Integrable f) (hfn : ∀ x, 0 ≤ f x)
    (hm : (∫ x, f x)/(2*Real.pi) ≤ 2) {R : ℝ} (hR : 1 ≤ R) :
    (2*Real.pi*Real.exp (circularMean u 1))/R ≤
      R*(∫ θ in -Real.pi..Real.pi, Real.exp (u (physicalCircle (0:Plane) R θ))) := by
  have hR0 : 0 < R := by linarith
  have hc : 0 < 2*Real.pi := by positivity
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR
  have hmean := circularMean_log_lower hu heq hf hfn hR
  have he : Real.exp (circularMean u 1-2*Real.log R) ≤ Real.exp (circularMean u R) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hm hlog
    linarith
  have hid : Real.exp (circularMean u 1-2*Real.log R) =
      Real.exp (circularMean u 1)/(R*R) := by
    rw [Real.exp_sub,show 2*Real.log R = Real.log R+Real.log R by ring,
      Real.exp_add,Real.exp_log hR0]
  rw [hid] at he
  have hj := circularMean_exp_le hu.continuous R
  have hs := ((le_div_iff₀ hc).mp (he.trans hj))
  apply (div_le_iff₀ hR0).mpr
  have hh := mul_le_mul_of_nonneg_right hs (mul_pos hR0 hR0).le
  have heq' : (Real.exp (circularMean u 1)/(R*R)*(2*Real.pi))*(R*R) =
      2*Real.pi*Real.exp (circularMean u 1) := by field_simp
  rw [heq'] at hh
  nlinarith

end RadialPower.ReversePohozaev
