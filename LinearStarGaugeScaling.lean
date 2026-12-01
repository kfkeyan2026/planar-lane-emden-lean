import LinearTestingSourceBounds
import Mathlib.Data.Real.Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Pointwise BigOperators
namespace RadialPower.Residual
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Exact homogeneity of the literal weighted supremum. Real sSup conventions
also handle empty or unbounded images, so no hidden finiteness is needed. -/
theorem starGauge_const_mul (Ω:Set E) (w f:E→ℝ) (a:ℝ) :
    starGauge Ω w (fun x=>a*f x)=|a| * starGauge Ω w f := by
  have he:(fun x=>|a*f x|/w x) '' Ω = |a| • ((fun x=>|f x|/w x) '' Ω) := by
    rw [←image_smul,image_image]
    congr 1
    funext x
    simp only [smul_eq_mul,abs_mul]
    ring
  unfold starGauge
  rw [he,Real.sSup_smul_of_nonneg (abs_nonneg a),smul_eq_mul]

theorem starGauge_const_mul_of_nonneg (Ω:Set E) (w f:E→ℝ) {a:ℝ} (ha:0≤a) :
    starGauge Ω w (fun x=>a*f x)=a*starGauge Ω w f := by
  rw [starGauge_const_mul,abs_of_nonneg ha]

theorem starGauge_div_pos (Ω:Set E) (w f:E→ℝ) {a:ℝ} (ha:0<a) :
    starGauge Ω w (fun x=>f x/a)=starGauge Ω w f/a := by
  simpa only [div_eq_mul_inv,mul_comm] using
    starGauge_const_mul_of_nonneg Ω w f (inv_nonneg.mpr ha.le)

theorem starGauge_pair_div_pos (Ω:Set E) (w f g:E→ℝ) {a:ℝ} (ha:0<a) :
    starGauge Ω w (fun x=>f x/a)+starGauge Ω w (fun x=>g x/a)=
      (starGauge Ω w f+starGauge Ω w g)/a := by
  rw [starGauge_div_pos Ω w f ha,starGauge_div_pos Ω w g ha,add_div]

end RadialPower.Residual
