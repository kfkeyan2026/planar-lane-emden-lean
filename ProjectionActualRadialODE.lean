import FinitePowerExistence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower.ProjectionTail

theorem regularEquation_hasDerivAt_deriv {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv w) (f r-deriv w r/r) r := by
  have he : deriv w =ᶠ[𝓝 r] dw := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (h.slope_eq_deriv ht.le).symm
  have hd := (h.equation r hr).congr_of_eventuallyEq he
  rwa [h.slope_eq_deriv hr.le] at hd

theorem powerSolution_second_order {p q s r : ℝ} (a : PowerSolution p q s)
    (hr : 0 < r) :
    HasDerivAt (deriv a.u) (-powerSource p (a.v r)-deriv a.u r/r) r ∧
    HasDerivAt (deriv a.v) (-powerSource q (a.u r)-deriv a.v r/r) r :=
  ⟨regularEquation_hasDerivAt_deriv a.equation_u hr,
    regularEquation_hasDerivAt_deriv a.equation_v hr⟩

end RadialPower.ProjectionTail

#print axioms RadialPower.ProjectionTail.regularEquation_hasDerivAt_deriv
#print axioms RadialPower.ProjectionTail.powerSolution_second_order
