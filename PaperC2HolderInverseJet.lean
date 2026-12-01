import PaperC2HolderChart
import ProjectionActualHolderJets
import SharpGraphLowerSourceHolder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace PlanarArxiv.BoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity RadialPower.SharpSchauder
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Exact Hessian of the affine map minus the scalar graph term. -/
theorem affine_graph_inverse_hessian {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ)
    (L : E →L[ℝ] E) (p : E →L[ℝ] ℝ) (a v : E) (x : E) (m : Fin 2 → E) :
    iteratedFDeriv ℝ 2 (fun y => L (y-a)-χ (p (y-a)) • v) x m =
      -(deriv (deriv χ) (p (x-a))*p (m 0)*p (m 1)) • v := by
  let B : E →L[ℝ] E := p.smulRight v
  have hp (y : E) : HasFDerivAt (fun z => p (z-a)) p y := by
    simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using
      p.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const a)
  have hfirst : fderiv ℝ (fun y => L (y-a)-χ (p (y-a)) • v) =
      fun y => L-deriv χ (p (y-a)) • B := by
    funext y
    have hh := ((hχ.differentiable (by norm_num)) (p (y-a))).hasDerivAt.comp_hasFDerivAt y (hp y)
    have hL : HasFDerivAt (fun z => L (z-a)) L y := by
      simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using
        L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const a)
    convert! (hL.sub (hh.smul_const v)).fderiv using 1
    ext z
    simp [B,ContinuousLinearMap.smulRight_apply,smul_smul]
  have hd := ((hχ.deriv'.differentiable one_ne_zero) (p (x-a))).hasDerivAt.comp_hasFDerivAt x (hp x)
  have hsecond : HasFDerivAt (fun y => L-deriv χ (p (y-a)) • B)
      (-((deriv (deriv χ) (p (x-a)) • p).smulRight B)) x :=
    (hd.smul_const B).const_sub L
  rw [iteratedFDeriv_two_apply,hfirst,hsecond.fderiv]
  simp only [neg_apply,ContinuousLinearMap.smulRight_apply,smul_apply,B,smul_smul]
  module

/-- A Holder bound for the actual scalar graph curvature controls the
actual ambient Hessian of the inverse chart. -/
theorem affine_graph_inverse_hessian_holder {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ)
    (L : E →L[ℝ] E) (p : E →L[ℝ] ℝ) (a v : E)
    {S : Set E} {α K : ℝ≥0}
    (hH : HolderOnWith K α (fun x => deriv (deriv χ) (p (x-a))) S) :
    ∃ J : ℝ≥0, HolderOnWith J α
      (iteratedFDeriv ℝ 2 (fun y => L (y-a)-χ (p (y-a)) • v)) S := by
  let C : ℝ := 4*(K:ℝ)*‖p‖^2*‖v‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨⟨C,hC⟩,holderOnWith_of_norm_sub_le hC ?_⟩
  intro x hx y hy
  have hh : |deriv (deriv χ) (p (x-a))-deriv (deriv χ) (p (y-a))| ≤
      (K:ℝ)*dist x y^(α:ℝ) := by
    simpa only [Real.dist_eq] using hH.dist_le hx hy
  have hb := plane_multilinear_two_norm_le_coordinate_bound
    (iteratedFDeriv ℝ 2 (fun y => L (y-a)-χ (p (y-a)) • v) x-
      iteratedFDeriv ℝ 2 (fun y => L (y-a)-χ (p (y-a)) • v) y)
    (N := (K:ℝ)*dist x y^(α:ℝ)*‖p‖^2*‖v‖) (by positivity) ?_
  · dsimp [C]
    convert hb using 1
    ring
  intro i j
  simp only [sub_apply,affine_graph_inverse_hessian hχ,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [←sub_smul]
  have he : -(deriv (deriv χ) (p (x-a))*p (EuclideanSpace.single i 1)*p (EuclideanSpace.single j 1))-
      -(deriv (deriv χ) (p (y-a))*p (EuclideanSpace.single i 1)*p (EuclideanSpace.single j 1)) =
      -(deriv (deriv χ) (p (x-a))-deriv (deriv χ) (p (y-a)))*
        p (EuclideanSpace.single i 1)*p (EuclideanSpace.single j 1) := by ring
  rw [he,norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_neg]
  have hi : |p (EuclideanSpace.single i 1)| ≤ ‖p‖ := by
    simpa using p.le_opNorm (EuclideanSpace.single i 1)
  have hj : |p (EuclideanSpace.single j 1)| ≤ ‖p‖ := by
    simpa using p.le_opNorm (EuclideanSpace.single j 1)
  calc
    _ ≤ ((K:ℝ)*dist x y^(α:ℝ))*‖p‖*‖p‖*‖v‖ := by gcongr
    _ = _ := by ring

end PlanarArxiv.BoundaryGeometry
