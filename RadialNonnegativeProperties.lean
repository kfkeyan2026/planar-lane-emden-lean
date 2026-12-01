import RadialNonnegativeGlobal
import FinitePowerSource

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialShooting

theorem RegularEquation.slope_nonneg {w dw f : ℝ → ℝ} (h : RegularEquation w dw f)
    (hf : ∀ t ≥ 0, 0 ≤ f t) {r : ℝ} (hr : 0<r) : 0 ≤ dw r := by
  have hi : 0 ≤ radialMass f r :=
    intervalIntegral.integral_nonneg hr.le (fun t ht => mul_nonneg ht.1 (hf t ht.1))
  rw [←h.flux hr.le] at hi
  exact nonneg_of_mul_nonneg_right hi hr

theorem RegularEquation.monotone_of_source_nonneg {w dw f : ℝ → ℝ} (h : RegularEquation w dw f)
    (hf : ∀ t ≥ 0, 0 ≤ f t) : MonotoneOn w (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    h.continuous
  · intro r hr
    rw [interior_Ici] at hr
    exact (h.derivative r hr.le).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    rw [←h.slope_eq_deriv hr.le]
    exact h.slope_nonneg hf hr

end RadialShooting

namespace RadialNonnegative

theorem Solution.central_bounds {D : SourceData} {s : ℝ} (sol : Solution D s) :
    ∀ r ≥ 0, sol.u r ≤ s ∧ sol.v r ≤ 0 := by
  have hu := sol.equation_u.neg.monotone_of_source_nonneg
    (fun r _ => by simpa only [neg_neg] using D.nonnegF (sol.v r))
  have hv := sol.equation_v.neg.monotone_of_source_nonneg
    (fun r _ => by simpa only [neg_neg] using D.nonnegG (sol.u r))
  intro r hr
  have hU := hu (show (0:ℝ)∈Ici 0 by simp) hr hr
  have hV := hv (show (0:ℝ)∈Ici 0 by simp) hr hr
  change -sol.u 0 ≤ -sol.u r at hU
  change -sol.v 0 ≤ -sol.v r at hV
  rw [sol.initial_u] at hU
  rw [sol.initial_v] at hV
  constructor <;> linarith

theorem solution_unique {D : SourceData} {s : ℝ} (a b : Solution D s) :
    ∀ r ≥ 0, a.u r=b.u r ∧ a.v r=b.v r := by
  intro r hr
  have hh := pair_difference_bound (a.equation_u.sub b.equation_u)
    (a.equation_v.sub b.equation_v) D.nonnegL hr (fun t _ => ?_)
  · simp only [a.initial_u,b.initial_u,a.initial_v,b.initial_v,sub_self,abs_zero,add_zero,zero_mul] at hh
    have hU : |a.u r-b.u r|=0 := by linarith [abs_nonneg (a.u r-b.u r),abs_nonneg (a.v r-b.v r)]
    have hV : |a.v r-b.v r|=0 := by linarith [abs_nonneg (a.u r-b.u r),abs_nonneg (a.v r-b.v r)]
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp hU),sub_eq_zero.mp (abs_eq_zero.mp hV)⟩
  · simp only [neg_sub_neg,abs_sub_comm (D.F (b.v t)),abs_sub_comm (D.G (b.u t))]
    nlinarith [D.lipschitzF (a.v t) (b.v t),D.lipschitzG (a.u t) (b.u t)]

end RadialNonnegative

#print axioms RadialShooting.RegularEquation.slope_nonneg
#print axioms RadialShooting.RegularEquation.monotone_of_source_nonneg
#print axioms RadialNonnegative.Solution.central_bounds
#print axioms RadialNonnegative.solution_unique
