import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.Convex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.MatchingGreen
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The true first-order Taylor remainder has a quadratic bound from actual
second derivatives on an open convex neighborhood. -/
theorem norm_first_remainder_of_second_bound {f : E → F} {s : Set E}
    (hs : IsOpen s) (hc : Convex ℝ s) (hf : ContDiffOn ℝ 2 f s)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z ∈ s, ‖iteratedFDeriv ℝ 2 f z‖ ≤ C)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y-f x-fderiv ℝ f x (y-x)‖ ≤ C*‖y-x‖^2 := by
  have hD (z : E) (hz : z ∈ s) : ContDiffAt ℝ 2 f z :=
    (hf z hz).contDiffAt (hs.mem_nhds hz)
  have hderiv (z : E) (hz : z ∈ s) : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hD z hz).fderiv_right (show (1 : ℕ∞ω)+1 ≤ 2 by norm_num)).differentiableAt (by norm_num)
  have hbound (z : E) (hz : z ∈ s) : ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hb z hz
  have hseg := hc.segment_subset hx hy
  have hdiff (z : E) (hz : z ∈ segment ℝ x y) :
      ‖fderiv ℝ f z-fderiv ℝ f x‖ ≤ C*‖y-x‖ := by
    exact (hc.norm_image_sub_le_of_norm_fderiv_le hderiv hbound hx (hseg hz)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hC)
  have ht := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (hD z (hseg hz)).differentiableAt (by norm_num)) hdiff
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  exact ht.trans_eq (by ring)

end RadialPower.MatchingGreen
