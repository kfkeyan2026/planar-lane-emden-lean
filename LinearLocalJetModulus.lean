import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Metric
open scoped ContDiff
namespace RadialPower.ProjectedLinear

/-- Actual C2 and the actual second jet bound imply a gradient Lipschitz
estimate on a convex set, with no substituted formal derivative fields. -/
theorem second_jet_bound_gradient_lipschitz
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S:Set E} (hS:Convex ℝ S) {f:E→ℝ} {L:ℝ}
    (hf:∀x∈S,ContDiffAt ℝ 2 f x)
    (hb:∀x∈S,‖iteratedFDeriv ℝ 2 f x‖≤L)
    {x y:E} (hx:x∈S) (hy:y∈S) :
    ‖fderiv ℝ f x-fderiv ℝ f y‖≤L*‖x-y‖ := by
  apply hS.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => ((hf z hz).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))
    ?_ hy hx
  intro z hz
  have he : ‖fderiv ℝ (fderiv ℝ f) z‖=‖iteratedFDeriv ℝ 2 f z‖ := by
    simpa only [norm_iteratedFDeriv_one] using
      (norm_iteratedFDeriv_fderiv (𝕜:=ℝ) (n:=1) (f:=f) (x:=z))
  rw [he]
  exact hb z hz

end RadialPower.ProjectedLinear

