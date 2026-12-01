import NormalizedBoundaryCooperativeComparison
import RadialLaplacian

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology

namespace PlanarPDE.NormalizedBoundary

theorem affine_coordinate_laplacian (e : Plane) (c : ℝ) (x : Plane) :
    Laplacian.laplacian (fun y => ⟪e, y⟫_ℝ - c) x = 0 := by
  have hf : fderiv ℝ (fun y : Plane => ⟪e, y⟫_ℝ - c) =
      fun _ => innerSL ℝ e := by
    funext y
    exact ((innerSL ℝ e).hasFDerivAt.sub_const c).fderiv
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_two_apply,
    hf, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, Finset.sum_const_zero]

theorem affine_coordinate_square_laplacian (e : Plane) (c : ℝ) (x : Plane) :
    Laplacian.laplacian (fun y => (⟪e, y⟫_ℝ - c) ^ 2) x = 2 * ‖e‖ ^ 2 := by
  have hc : ContDiffAt ℝ 2 (fun y : Plane => ⟪e, y⟫_ℝ - c) x :=
    (innerSL ℝ e).contDiff.contDiffAt.sub contDiffAt_const
  have hd : fderiv ℝ (fun y : Plane => ⟪e, y⟫_ℝ - c) x = innerSL ℝ e :=
    ((innerSL ℝ e).hasFDerivAt.sub_const c).fderiv
  have he := hc.laplacian_norm_sq
  simp only [Real.norm_eq_abs, sq_abs, affine_coordinate_laplacian, inner_zero_right,
    mul_zero, zero_add, hd, ContinuousLinearMap.hilbertSchmidtInner,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] at he
  rw [(stdOrthonormalBasis ℝ Plane).sum_sq_inner_left] at he
  exact he

def stripBarrier (e : Plane) (c h : ℝ) (x : Plane) : ℝ :=
  2 * h ^ 2 - (⟪e, x⟫_ℝ - c) ^ 2

theorem stripBarrier_contDiff (e : Plane) (c h : ℝ) :
    ContDiff ℝ ⊤ (stripBarrier e c h) := by
  exact contDiff_const.sub (((innerSL ℝ e).contDiff.sub contDiff_const).pow 2)

theorem stripBarrier_laplacian (e : Plane) (c h : ℝ) (x : Plane) :
    -Laplacian.laplacian (stripBarrier e c h) x = 2 * ‖e‖ ^ 2 := by
  have hs : ContDiffAt ℝ 2 (fun y : Plane => (⟪e, y⟫_ℝ - c) ^ 2) x :=
    ((innerSL ℝ e).contDiff.contDiffAt.sub contDiffAt_const).pow 2
  change -(Laplacian.laplacian ((fun _ : Plane => (2 : ℝ) * h ^ 2) -
    (fun y : Plane => (⟪e, y⟫_ℝ - c) ^ 2)) x) = _
  rw [ContDiffAt.laplacian_sub contDiffAt_const hs, laplacian_const,
    affine_coordinate_square_laplacian]
  simp

/-- A genuine one-sided cooperative maximum principle in an arbitrarily oriented
strip. Its width depends on a bound for the actual coupling coefficients. -/
theorem coupled_nonnegative_in_strip
    {D : Set Plane} (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {u v a b : Plane → ℝ} {e : Plane} {c h C : ℝ}
    (he : ‖e‖ = 1) (hh : 0 < h) (hC : 0 ≤ C) (hsmall : C * h ^ 2 < 1)
    (hstrip : ∀ x ∈ closure D, |⟪e, x⟫_ℝ - c| ≤ h)
    (hu : ContinuousOn u (closure D)) (hv : ContinuousOn v (closure D))
    (hu2 : ∀ x ∈ D, ContDiffAt ℝ 2 u x)
    (hv2 : ∀ x ∈ D, ContDiffAt ℝ 2 v x)
    (ha : ∀ x ∈ D, 0 ≤ a x ∧ a x ≤ C)
    (hb : ∀ x ∈ D, 0 ≤ b x ∧ b x ≤ C)
    (hEqU : ∀ x ∈ D, a x * v x ≤ -Laplacian.laplacian u x)
    (hEqV : ∀ x ∈ D, b x * u x ≤ -Laplacian.laplacian v x)
    (hboundary : ∀ x ∈ frontier D, 0 ≤ u x ∧ 0 ≤ v x) :
    ∀ x ∈ closure D, 0 ≤ u x ∧ 0 ≤ v x := by
  have hlow (x : Plane) (hx : x ∈ closure D) : h ^ 2 ≤ stripBarrier e c h x := by
    have hs := sq_le_sq₀ (abs_nonneg (⟪e, x⟫_ℝ - c)) hh.le |>.mpr (hstrip x hx)
    simp only [sq_abs] at hs
    dsimp [stripBarrier]
    linarith
  have hhigh (x : Plane) : stripBarrier e c h x ≤ 2 * h ^ 2 := by
    dsimp [stripBarrier]
    nlinarith [sq_nonneg (⟪e, x⟫_ℝ - c)]
  have hsuper (f : Plane → ℝ) (hf : ∀ x ∈ D, 0 ≤ f x ∧ f x ≤ C)
      (x : Plane) (hx : x ∈ D) :
      0 < -Laplacian.laplacian (stripBarrier e c h) x - f x * stripBarrier e c h x := by
    rw [stripBarrier_laplacian, he]
    have hm := mul_le_mul (hf x hx).2 (hhigh x)
      (le_trans (sq_nonneg h) (hlow x (subset_closure hx))) hC
    nlinarith
  exact coupled_nonnegative_of_positive_supersolution hD hbD hu hv
    (stripBarrier_contDiff e c h).continuous.continuousOn hu2 hv2
    (fun x _ => (stripBarrier_contDiff e c h).contDiffAt.of_le (by norm_num))
    (fun x hx => lt_of_lt_of_le (sq_pos_of_pos hh) (hlow x hx))
    (fun x hx => (ha x hx).1) (fun x hx => (hb x hx).1)
    (hsuper a ha) (hsuper b hb) hEqU hEqV hboundary

end PlanarPDE.NormalizedBoundary
