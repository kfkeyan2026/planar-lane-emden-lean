import FinitePowerExistence
import EndpointRadialBounds
import RadialShootingComplete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory PlanarRadial RadialShooting
noncomputable section

namespace RadialPower

theorem PowerSolution.quadratic_bounds {p q s : ℝ} (sol : PowerSolution p q s)
    (hp : 0 < p) (hq : 0 < q) {r : ℝ} (hr : 0 ≤ r) :
    s-r^2/4 ≤ sol.u r ∧ sol.u r ≤ s ∧
      -Real.exp s*r^2/4 ≤ sol.v r ∧ sol.v r ≤ 0 := by
  have hu := sol.equation_u.neg.quadratic_upper (M := 1) (fun t ht => ?_) hr
  · have hv := sol.equation_v.neg.quadratic_upper (M := Real.exp s) (fun t ht => ?_) hr
    · change -sol.u r ≤ -sol.u 0+1*r^2/4 at hu
      change -sol.v r ≤ -sol.v 0+Real.exp s*r^2/4 at hv
      rw [sol.initial_u] at hu
      rw [sol.initial_v] at hv
      exact ⟨by linarith,(sol.central_bounds r hr).1,by linarith,(sol.central_bounds r hr).2⟩
    · simp only [neg_neg]
      exact (powerSource_le_exp hq _).trans (Real.exp_le_exp.mpr (sol.central_bounds t ht).1)
  · simp only [neg_neg]
    exact (powerSource_le_exp hp _).trans (Real.exp_le_one_iff.mpr (sol.central_bounds t ht).2)

/-- Compact-radius bounds are uniform in both exponents. -/
theorem PowerSolution.compact_argument_bounds {p q s S R r : ℝ}
    (sol : PowerSolution p q s) (hp : 0 < p) (hq : 0 < q)
    (hs : |s| ≤ S) (hr : r ∈ Icc 0 R) :
    |sol.u r| ≤ S+(1+Real.exp S)*R^2 ∧
      |sol.v r| ≤ S+(1+Real.exp S)*R^2 := by
  have hS : 0 ≤ S := (abs_nonneg s).trans hs
  have hR : 0 ≤ R := hr.1.trans hr.2
  have hsq : r^2 ≤ R^2 := by nlinarith [hr.1,hr.2]
  have he : Real.exp s ≤ Real.exp S := Real.exp_le_exp.mpr ((le_abs_self s).trans hs)
  have hb := sol.quadratic_bounds hp hq hr.1
  have hpR : 0 ≤ Real.exp S*R^2 := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have heR : Real.exp s*r^2 ≤ Real.exp S*R^2 :=
    mul_le_mul he hsq (sq_nonneg _) (Real.exp_pos _).le
  constructor
  · apply abs_le.mpr
    constructor <;> nlinarith [(abs_le.mp hs).1,(abs_le.mp hs).2,sq_nonneg R]
  · apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg R]

end RadialPower

#print axioms RadialPower.PowerSolution.quadratic_bounds
#print axioms RadialPower.PowerSolution.compact_argument_bounds
