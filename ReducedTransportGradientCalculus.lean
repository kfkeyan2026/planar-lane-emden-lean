import ReducedCorrectionGradientDerivative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.ReducedC1

/-- On a moving circle the spatial velocity is constant. Symmetry of the
actual C2 Hessian identifies the gradient of the transported scalar field. -/
theorem gradient_transport_constant_velocity {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f d : E → ℝ) (v x : E) (hf : ContDiffAt ℝ 2 f x)
    (hd : DifferentiableAt ℝ d x) :
    fderiv ℝ (fun y => d y+fderiv ℝ f y v) x =
      fderiv ℝ d x+fderiv ℝ (fderiv ℝ f) x v := by
  have hg : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_fun_add hd (hg.clm_apply (differentiableAt_const v)),
    fderiv_clm_apply hg (differentiableAt_const v)]
  congr 1
  apply ContinuousLinearMap.ext
  intro w
  simpa using (hf.isSymmSndFDerivAt (by simp)).eq w v

/-- The same identity holds for a locally constant velocity field,
as supplied by the cutoff plateau around each moving circle. -/
theorem gradient_transport_plateau {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f d : E → ℝ) (V : E → E) (v x : E)
    (hf : ContDiffAt ℝ 2 f x) (hd : DifferentiableAt ℝ d x)
    (hV : ∀ᶠ y in 𝓝 x,V y=v) :
    fderiv ℝ (fun y => d y+fderiv ℝ f y (V y)) x =
      fderiv ℝ d x+fderiv ℝ (fderiv ℝ f) x v := by
  have he : (fun y => d y+fderiv ℝ f y (V y)) =ᶠ[𝓝 x]
      (fun y => d y+fderiv ℝ f y v) := by
    filter_upwards [hV] with y hy
    rw [hy]
  rw [he.fderiv_eq]
  exact gradient_transport_constant_velocity f d v x hf hd

end RadialPower.ReducedC1
