import LinearActualAngularProfiles
import Mathlib.Analysis.InnerProductSpace.Laplacian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse

/-- The trace of a genuine bilinear form in a rotated orthonormal frame. -/
theorem complex_bilinear_rotated_trace (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) {e : ℂ}
    (he : ‖e‖ = 1) : B e e + B (Complex.I*e) (Complex.I*e) = B 1 1+B Complex.I Complex.I := by
  have hnorm : e.re^2+e.im^2=1 := by
    have h := Complex.sq_norm e
    rw [he,Complex.normSq_apply] at h
    nlinarith
  have heq : e = e.re • (1:ℂ)+e.im • Complex.I := by apply Complex.ext <;> simp
  have hieq : Complex.I*e = (-e.im) • (1:ℂ)+e.re • Complex.I := by apply Complex.ext <;> simp
  have hB (a b : ℝ) :
      B (a • (1:ℂ)+b • Complex.I) (a • (1:ℂ)+b • Complex.I) =
        a*a*B 1 1+a*b*B 1 Complex.I+b*a*B Complex.I 1+b*b*B Complex.I Complex.I := by
    simp only [map_add,map_smul,add_apply,smul_apply,
      smul_eq_mul]
    ring
  calc
    _ = (e.re^2+e.im^2)*(B 1 1+B Complex.I Complex.I) := by
      have h1 : B e e = B (e.re • (1:ℂ)+e.im • Complex.I) (e.re • (1:ℂ)+e.im • Complex.I) :=
        congrArg (fun z => B z z) heq
      have h2 : B (Complex.I*e) (Complex.I*e) =
          B ((-e.im) • (1:ℂ)+e.re • Complex.I) ((-e.im) • (1:ℂ)+e.re • Complex.I) :=
        congrArg (fun z => B z z) hieq
      rw [h1,h2,hB,hB]
      ring
    _ = _ := by rw [hnorm,one_mul]


/-- The actual Hessian trace in the radial and tangent unit directions. -/
theorem laplacian_complex_rotated (f : ℂ → ℝ) (z : ℂ) {e : ℂ} (he : ‖e‖=1) :
    Laplacian.laplacian f z =
      fderiv ℝ (fderiv ℝ f) z e e +
        fderiv ℝ (fderiv ℝ f) z (Complex.I*e) (Complex.I*e) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  exact (complex_bilinear_rotated_trace (fderiv ℝ (fderiv ℝ f) z) he).symm

end RadialPower.LinearInverse
