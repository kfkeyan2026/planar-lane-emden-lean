import PlanarPDE
import Mathlib.Tactic.Ring

open Set Filter InnerProductSpace DifferentialGeometry.Analysis
open scoped Topology

namespace PlanarPDE

lemma second_deriv_rpow {t r : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (fun y : ℝ => y ^ r))
      (r * (r-1) * t ^ (r-2)) t := by
  have hnear : deriv (fun y : ℝ => y ^ r) =ᶠ[𝓝 t] (fun y => r * y ^ (r-1)) := by
    filter_upwards [eventually_ne_nhds ht.ne'] with y hy
    exact (Real.hasDerivAt_rpow_const (p := r) (Or.inl hy)).deriv
  have hd := (Real.hasDerivAt_rpow_const (p := r-1) (Or.inl ht.ne')).const_mul r
  have he : r-1-1 = r-2 := by ring
  have hd' : HasDerivAt (fun y : ℝ => r*y^(r-1))
      (r*(r-1)*t^(r-2)) t := by simpa only [he,mul_assoc] using hd
  exact hd'.congr_of_eventuallyEq hnear

lemma second_fderiv_rpow_apply {t r : ℝ} (ht : 0 < t) (a b : ℝ) :
    fderiv ℝ (fderiv ℝ (fun y : ℝ => y ^ r)) t a b =
      r*(r-1)*t^(r-2)*a*b := by
  have hg : ContDiffAt ℝ 2 (fun y : ℝ => y^r) t := Real.contDiffAt_rpow_const_of_ne ht.ne'
  have hdd := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hEq : fderiv ℝ (fun y => fderiv ℝ (fun z : ℝ => z^r) y b) t a =
      fderiv ℝ (fderiv ℝ (fun z : ℝ => z^r)) t a b := by
    rw [fderiv_clm_apply hdd (differentiableAt_const b)]
    simp
  rw [← hEq]
  have hfun : (fun y => fderiv ℝ (fun z : ℝ => z^r) y b) =
      (fun y => deriv (fun z : ℝ => z^r) y * b) := by
    funext y
    exact fderiv_eq_deriv_mul
  rw [hfun,fderiv_eq_deriv_mul,((second_deriv_rpow ht).mul_const b).deriv]
  ring

/-- The nonnegative Hessian term of the actual Laplacian chain rule. -/
theorem laplacian_rpow_lower {u : Plane → ℝ} {x : Plane} {r : ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hux : 0 < u x) (hr : 1 ≤ r) :
    r * (u x)^(r-1) * Laplacian.laplacian u x ≤
      Laplacian.laplacian (fun y => (u y)^r) x := by
  have hg : ContDiffAt ℝ 2 (fun t : ℝ => t^r) (u x) :=
    Real.contDiffAt_rpow_const_of_ne hux.ne'
  change _ ≤ Laplacian.laplacian ((fun t : ℝ => t^r) ∘ u) x
  rw [hu.laplacian_comp hg, fderiv_eq_deriv_mul,
    (Real.hasDerivAt_rpow_const (p := r) (Or.inl hux.ne')).deriv]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro i _
  rw [second_fderiv_rpow_apply hux]
  have hc : 0 ≤ r*(r-1)*(u x)^(r-2) := by positivity
  nlinarith [sq_nonneg (fderiv ℝ u x (stdOrthonormalBasis ℝ Plane i))]

end PlanarPDE

#print axioms PlanarPDE.laplacian_rpow_lower
