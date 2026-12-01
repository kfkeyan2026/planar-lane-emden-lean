import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.Rescaling
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
namespace RadialPower.IndividualPeaks
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem affine_rescaling_gradient (U:Plane→ℝ) (ξ y:Plane) {δ c:ℝ}
    (hδ:δ≠0) (hc:c≠0) :
    fderiv ℝ (fun z=>c*U (ξ+δ • z)) y=(c*δ) • fderiv ℝ U (ξ+δ • y) := by
  have hj:=DifferentialGeometry.Analysis.iteratedFDeriv_smul_comp_smul_of_ne_zero
    (fun x:Plane=>U (ξ+x)) δ c hδ hc 1 y
  simp only [smul_eq_mul,iteratedFDeriv_comp_add_left,pow_one] at hj
  ext v
  have hh:=congrArg (fun J:ContinuousMultilinearMap ℝ (fun _ : Fin 1=>Plane) ℝ=>J ![v]) hj
  simpa only [iteratedFDeriv_one_apply,Matrix.cons_val_zero,smul_apply,smul_eq_mul] using hh

theorem affine_rescaling_hessian (U:Plane→ℝ) (ξ y:Plane) {δ c:ℝ}
    (hδ:δ≠0) (hc:c≠0) :
    fderiv ℝ (fderiv ℝ (fun z=>c*U (ξ+δ • z))) y=
      (c*δ^2) • fderiv ℝ (fderiv ℝ U) (ξ+δ • y) := by
  have hj:=DifferentialGeometry.Analysis.iteratedFDeriv_smul_comp_smul_of_ne_zero
    (fun x:Plane=>U (ξ+x)) δ c hδ hc 2 y
  simp only [smul_eq_mul,iteratedFDeriv_comp_add_left] at hj
  ext v w
  have hh:=congrArg (fun J:ContinuousMultilinearMap ℝ (fun _ : Fin 2=>Plane) ℝ=>J ![v,w]) hj
  simpa only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    smul_apply,smul_eq_mul] using hh

/-- Exact ordinary gradient and Hessian transport for the manuscript's
normalization, valid at every point under its nonzero physical scales. -/
theorem normalized_physical_derivatives (U:Plane→ℝ) (ξ y:Plane) {δ q A:ℝ}
    (hδ:0<δ) (hq:0<q) (hA:0<A) :
    let f:=fun z=>q*(U (ξ+δ • z)/A-1)
    fderiv ℝ f y=(q*δ/A) • fderiv ℝ U (ξ+δ • y) ∧
    fderiv ℝ (fderiv ℝ f) y=(q*δ^2/A) • fderiv ℝ (fderiv ℝ U) (ξ+δ • y) ∧
    (fderiv ℝ f y=0 ↔ fderiv ℝ U (ξ+δ • y)=0) := by
  intro f
  have hc: q/A≠0:=ne_of_gt (div_pos hq hA)
  have he:f=(fun z=>(q/A)*U (ξ+δ • z)-q):=by funext z; dsimp [f]; ring
  have hd:fderiv ℝ f=fderiv ℝ (fun z=>(q/A)*U (ξ+δ • z)):=by
    funext z
    rw [he,fderiv_sub_const]
  have hg:fderiv ℝ f y=(q*δ/A) • fderiv ℝ U (ξ+δ • y):=by
    rw [hd,affine_rescaling_gradient U ξ y hδ.ne' hc]
    congr 1
    ring
  refine ⟨hg,?_,?_⟩
  · rw [hd,affine_rescaling_hessian U ξ y hδ.ne' hc]
    congr 1
    ring
  · rw [hg]
    exact smul_eq_zero.trans (or_iff_right (ne_of_gt (div_pos (mul_pos hq hδ) hA)))

end RadialPower.IndividualPeaks
