import CenterFirstEvaluationTaylor
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology
namespace PlanarPDE.NormalizedBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A genuine quadratic lower support produces a globally separating exterior
ball. The same ball meets the closed set only at the specified point. -/
theorem quadratic_support_strict_exterior_ball {S : Set E} {x v : E}
    (hv : v ≠ 0) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hsupport : ∀z∈S, dist z x < r →
      -(C*‖z-x‖^2) ≤ ⟪v,z-x⟫_ℝ) :
    ∃a : ℝ, 0 < a ∧ ∀z∈S, z ≠ x →
      dist x (x-a • v) < dist z (x-a • v) := by
  let a : ℝ := min (1/(4*(C+1))) (r/(4*(‖v‖+1)))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have haC : 4*a*(C+1) ≤ 1 := by
    have h := min_le_left (1/(4*(C+1))) (r/(4*(‖v‖+1)))
    have hh := (le_div_iff₀ (show 0 < 4*(C+1) by positivity)).mp h
    dsimp [a]
    nlinarith [hh]
  have har : 4*a*(‖v‖+1) ≤ r := by
    have h := min_le_right (1/(4*(C+1))) (r/(4*(‖v‖+1)))
    have hh := (le_div_iff₀ (show 0 < 4*(‖v‖+1) by positivity)).mp h
    dsimp [a]
    nlinarith [hh]
  have hb : dist x (x-a • v) = a*‖v‖ := by
    rw [dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  refine ⟨a,ha,?_⟩
  intro z hz hzx
  by_cases hnear : dist z x < r
  · have hs := hsupport z hz hnear
    have hn : 0 < ‖z-x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzx))
    have hidentity : dist z (x-a • v)^2 =
        ‖z-x‖^2+2*a*⟪v,z-x⟫_ℝ+a^2*‖v‖^2 := by
      rw [dist_eq_norm,sub_sub_eq_add_sub]
      have he : z+a • v-x = (z-x)+a • v := by abel
      rw [he,norm_add_sq_real,inner_smul_right,real_inner_comm,norm_smul,
        Real.norm_eq_abs,abs_of_pos ha]
      ring
    rw [hb]
    have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*a by positivity)
    have hc : 2*a*C ≤ (1:ℝ)/2 := by nlinarith
    have hc' := mul_le_mul_of_nonneg_right hc hn.le
    nlinarith [show 0 ≤ dist z (x-a • v) from dist_nonneg]
  · have ht := dist_triangle z (x-a • v) x
    rw [dist_comm (x-a • v) x,hb] at ht
    rw [hb]
    have : r ≤ dist z x := le_of_not_gt hnear
    nlinarith [norm_nonneg v]

/-- At a regular level of a C2 defining function, local membership on its
nonnegative side supplies the quadratic support, and hence a strict exterior ball. -/
theorem regular_defining_function_strict_exterior_ball [CompleteSpace E]
    {S : Set E} {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hfx : f x = 0)
    (hdf : fderiv ℝ f x ≠ 0)
    (hside : ∀ᶠz in 𝓝 x,z∈S → 0 ≤ f z) :
    ∃b : E, 0 < dist x b ∧ ∀z∈S,z ≠ x → dist x b < dist z b := by
  let v : E := (toDual ℝ E).symm (fderiv ℝ f x)
  have hv : v ≠ 0 := by
    intro hh
    apply hdf
    have h := (toDual ℝ E).apply_symm_apply (fderiv ℝ f x)
    rw [show (toDual ℝ E).symm (fderiv ℝ f x) = v from rfl,hh,map_zero] at h
    exact h.symm
  obtain ⟨r,C,hr,hC,htaylor⟩ := RadialPower.ReducedEquations.contDiffAt_two_local_quadratic hf
  obtain ⟨s,hs,hsideball⟩ := Metric.eventually_nhds_iff_ball.mp hside
  have hsupport : ∀z∈S,dist z x < min r s →
      -(C*‖z-x‖^2) ≤ ⟪v,z-x⟫_ℝ := by
    intro z hz hdist
    have hp := hsideball z (lt_of_lt_of_le hdist (min_le_right _ _)) hz
    have hq := htaylor z (lt_of_lt_of_le hdist (min_le_left _ _))
    have hd : fderiv ℝ f x (z-x) = ⟪v,z-x⟫_ℝ := by
      have h := (toDual ℝ E).apply_symm_apply (fderiv ℝ f x)
      exact congrArg (fun L : E →L[ℝ] ℝ => L (z-x)) h.symm
    rw [hfx,sub_zero,hd,Real.norm_eq_abs] at hq
    linarith [(abs_le.mp hq).2]
  obtain ⟨a,ha,hstrict⟩ := quadratic_support_strict_exterior_ball hv hC.le
    (lt_min hr hs) hsupport
  refine ⟨x-a • v,?_,hstrict⟩
  rw [dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  exact mul_pos ha (norm_pos_iff.mpr hv)

end PlanarPDE.NormalizedBoundary
