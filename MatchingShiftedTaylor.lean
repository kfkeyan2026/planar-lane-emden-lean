import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace PlanarMatching.Shifted
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A genuine first-order Taylor estimate with a common actual second-
derivative bound, in either direction along the interval. -/
theorem first_order_taylor_bound {f : ℝ → E} {l u B a b : ℝ}
    (hB : 0≤B) (hf : ∀ s∈Icc l u, ContDiffAt ℝ 2 f s)
    (hdd : ∀ s∈Icc l u, ‖deriv (deriv f) s‖≤B)
    (ha : a∈Icc l u) (hb : b∈Icc l u) :
    ‖deriv f b-deriv f a‖≤B*|b-a| ∧
      ‖f b-f a-(b-a) • deriv f a‖≤B*|b-a|^2 := by
  have hd (s : ℝ) (hs : s∈Icc l u) : DifferentiableAt ℝ (deriv f) s :=
    ((hf s hs).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hlip (s : ℝ) (hs : s∈Icc l u) :
      ‖deriv f s-deriv f a‖≤B*|s-a| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc l u).norm_image_sub_le_of_norm_deriv_le hd hdd ha hs
  refine ⟨hlip b hb,?_⟩
  let F : ℝ → E := fun s=>f s-f a-(s-a) • deriv f a
  have hsub : uIcc a b ⊆ Icc l u := uIcc_subset_Icc ha hb
  have hF (s : ℝ) (hs : s∈uIcc a b) :
      HasDerivAt F (deriv f s-deriv f a) s := by
    have hh := (((hf s (hsub hs)).differentiableAt (by norm_num)).hasDerivAt.sub_const
      (f a)).sub (((hasDerivAt_id s).sub_const a).smul_const (deriv f a))
    convert! hh using 1
    simp only [one_smul]
  have hFd (s : ℝ) (hs : s∈uIcc a b) : ‖deriv F s‖≤B*|b-a| := by
    rw [(hF s hs).deriv]
    exact (hlip s (hsub hs)).trans
      (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hs) hB)
  have hh := (convex_uIcc a b).norm_image_sub_le_of_norm_deriv_le
    (fun s hs=>(hF s hs).differentiableAt) hFd left_mem_uIcc right_mem_uIcc
  simpa [F,Real.norm_eq_abs,pow_two,mul_assoc] using hh

end PlanarMatching.Shifted
