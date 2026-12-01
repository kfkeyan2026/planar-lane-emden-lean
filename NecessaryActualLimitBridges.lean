import NecessaryLocalSequence
import NecessaryEntirePDELimit
import NecessaryBoundaryMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace RadialPower.LocalDefects
local notation "E" => EuclideanSpace ℝ (Fin 2)
namespace PositiveLocalSequence
variable {D : PlanarPDE.Domain}

/-- The limiting entire equations for the same actual normalized sequence.
The finite-parameter PDE and expansion of the rescaled disks are internal. -/
theorem actual_entire_limit (s : PositiveLocalSequence D) {U V : E → ℝ}
    (hu : ∀ x,Tendsto (fun n => s.U n x) atTop (𝓝 (U x)))
    (hv : ∀ x,Tendsto (fun n => s.V n x) atTop (𝓝 (V x)))
    (hu2 : ∀ x,Tendsto (fun n => iteratedFDeriv ℝ 2 (s.U n) x) atTop
      (𝓝 (iteratedFDeriv ℝ 2 U x)))
    (hv2 : ∀ x,Tendsto (fun n => iteratedFDeriv ℝ 2 (s.V n) x) atTop
      (𝓝 (iteratedFDeriv ℝ 2 V x))) :
    ∀ x,-Laplacian.laplacian U x=Real.exp (V x) ∧
      -Laplacian.laplacian V x=Real.exp (U x) := by
  apply entire_system_of_local_jets s.p_tendsto s.q_tendsto s.scales_diverge.2.1
    (u := s.U) (v := s.V) (R := s.radius) ?_ hu hv hu2 hv2
  intro n x hx
  have h := s.actual_normalized_pde n x (ball_subset_closedBall hx)
  exact ⟨h.1.le,h.2.1.le,h.2.2⟩

/-- Boundary matching for actual positive solutions. Mass and logarithmic
moment limits are explicit inputs to this intermediate bridge, to be supplied
by ordinary tightness. They are not asserted as consequences here. -/
theorem actual_scale_ratio_limits (s : PositiveLocalSequence D) {a b U₀ V₀ : ℝ}
    (ha : Tendsto s.massU atTop (𝓝 a)) (hb : Tendsto s.massV atTop (𝓝 b))
    (hU : Tendsto (fun n => s.U n 0) atTop (𝓝 U₀))
    (hV : Tendsto (fun n => s.V n 0) atTop (𝓝 V₀))
    (hbu : Tendsto s.boundaryU atTop (𝓝 0))
    (hbv : Tendsto s.boundaryV atTop (𝓝 0))
    (hju : Tendsto (fun n => s.logMomentU n/s.logScale n) atTop (𝓝 0))
    (hjv : Tendsto (fun n => s.logMomentV n/s.logScale n) atTop (𝓝 0))
    (hb₀ : b ≠ 0) :
    Tendsto (fun n => s.q n/s.logScale n) atTop (𝓝 a) ∧
    Tendsto (fun n => s.p n/s.logScale n) atTop (𝓝 b) ∧
    Tendsto (fun n => s.q n/s.p n) atTop (𝓝 (a/b)) ∧
    Tendsto (fun n => s.logScale n/s.p n) atTop (𝓝 (1/b)) := by
  have hL := s.scales_diverge.1
  have hqL := exponent_scale_limit_of_boundary_green
    (fun n => (s.actual_boundary_green n).1) hL ha hU hbu hju
  have hpL := exponent_scale_limit_of_boundary_green
    (fun n => (s.actual_boundary_green n).2) hL hb hV hbv hjv
  refine ⟨hqL,hpL,?_,?_⟩
  · apply (hqL.div hpL hb₀).congr'
    filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
    exact div_div_div_cancel_right₀ hn.ne' (s.q n) (s.p n)
  · simpa only [inv_div,one_div] using hpL.inv₀ hb₀

end PositiveLocalSequence
end RadialPower.LocalDefects
