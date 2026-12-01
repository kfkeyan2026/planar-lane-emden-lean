import ReducedFiniteC1Perturbation
import ReducedCanonicalGreenPole

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators
namespace RadialPower.ReducedEquations
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem finite_sum_gradient_bound {N:ℕ} (G:Fin N→E→ℝ) (c:ℝ)
    {x:E} {B:ℝ} (hB:0≤B) (hG:∀j,ContDiffAt ℝ 1 (G j) x)
    (hGb:∀j,‖fderiv ℝ (G j) x‖≤B) :
    ‖DeGiorgi.smoothGradField (fun y=>c*(∑j,G j y)) x‖≤(N:ℝ)*|c| *B := by
  have hb:∀j:Fin N,|(fun _ : Fin N=>c) j-0|≤|c|:=by intro j; simp
  have hh:=(finite_coefficient_derivative_error G (fun _=>c) 0
    (abs_nonneg c) hB hG hGb hb).2.2
  simp only [zero_mul] at hh
  have hz:fderiv ℝ (fun _ : E=>(0:ℝ)) x=0:=by simp
  rw [hz,sub_zero] at hh
  rw [smoothGradField_norm_eq_fderiv]
  simpa only [Finset.mul_sum] using hh

end RadialPower.ReducedEquations
