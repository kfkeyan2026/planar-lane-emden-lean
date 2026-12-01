import ProjectionGraphEllipticity
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace RadialPower.ProjectionBoundaryGeometry

/-- Genuine second-order chain rule, without a global smoothness hypothesis. -/
theorem second_fderiv_comp
    {A E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : A → E} {g : E → F} {x : A}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x)) (v w : A) :
    fderiv ℝ (fderiv ℝ (g ∘ f)) x v w =
      fderiv ℝ g (f x) (fderiv ℝ (fderiv ℝ f) x v w) +
        fderiv ℝ (fderiv ℝ g) (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) := by
  have hdf := hf.differentiableAt (by norm_num)
  have hddf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hddg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hnear : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x]
      (fun q => (fderiv ℝ g (f q)).comp (fderiv ℝ f q)) := by
    filter_upwards [hf.eventually (by norm_num),
      hdf.continuousAt (hg.eventually (by norm_num))] with q hq hgq
    change ContDiffAt ℝ 2 g (f q) at hgq
    exact fderiv_comp q (hgq.differentiableAt (by norm_num)) (hq.differentiableAt (by norm_num))
  rw [hnear.fderiv_eq, fderiv_clm_comp (c := fun q => fderiv ℝ g (f q)) (d := fderiv ℝ f)
    (hddg.comp x hdf) hddf]
  rw [fderiv_fun_comp x hddg hdf]
  rfl

theorem second_fderiv_apply_const
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (fun y => fderiv ℝ f y w) x v = fderiv ℝ (fderiv ℝ f) x v w := by
  rw [fderiv_clm_apply ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)) (differentiableAt_const w)]
  simp

theorem graphLift_contDiffAt_two {ψ : ℝ → ℝ} {z : Coordinates}
    (hψ : ContDiffAt ℝ 2 ψ z.1) : ContDiffAt ℝ 2 (graphLift ψ) z :=
  contDiffAt_fst.prodMk (contDiffAt_snd.add (hψ.comp z contDiffAt_fst))

theorem graphLift_second_fderiv {ψ : ℝ → ℝ} {z : Coordinates}
    (hψ : ContDiffAt ℝ 2 ψ z.1) (v w : Coordinates) :
    fderiv ℝ (fderiv ℝ (graphLift ψ)) z v w =
      (0,deriv (deriv ψ) z.1*v.1*w.1) := by
  have hfirst : (fun y => fderiv ℝ (graphLift ψ) y w) =ᶠ[𝓝 z]
      (fun y : Coordinates => (w.1,w.2+deriv ψ y.1*w.1)) := by
    filter_upwards [continuousAt_fst (hψ.eventually (by norm_num))] with y hy
    change ContDiffAt ℝ 2 ψ y.1 at hy
    rw [(graphLift_hasFDerivAt (hy.differentiableAt (by norm_num)).hasDerivAt y.2).fderiv]
    simp [liftDerivative]
  have hd : HasFDerivAt (fun y : Coordinates => deriv ψ y.1)
      (deriv (deriv ψ) z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    have h := (hψ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    convert! h.hasDerivAt.hasFDerivAt.comp z
      (hasFDerivAt_fst : HasFDerivAt (Prod.fst : Coordinates → ℝ)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) z) using 1
    apply ContinuousLinearMap.ext
    intro y
    simp [mul_comm]
  have hh := (hasFDerivAt_const w.1 z).prodMk
    ((hasFDerivAt_const w.2 z).add (hd.mul_const w.1))
  rw [← second_fderiv_apply_const (graphLift_contDiffAt_two hψ) v w, hfirst.fderiv_eq]
  have he := congrArg (fun L : Coordinates →L[ℝ] Coordinates => L v) hh.fderiv
  simpa [mul_assoc,mul_comm,mul_left_comm] using he

theorem graphLift_composed_hessian {ψ : ℝ → ℝ} {u : Coordinates → ℝ}
    {z : Coordinates} (hψ : ContDiffAt ℝ 2 ψ z.1)
    (hu : ContDiffAt ℝ 2 u (graphLift ψ z)) (v w : Coordinates) :
    fderiv ℝ (fderiv ℝ (u ∘ graphLift ψ)) z v w =
      fderiv ℝ u (graphLift ψ z) (0,deriv (deriv ψ) z.1*v.1*w.1) +
      fderiv ℝ (fderiv ℝ u) (graphLift ψ z)
        (liftDerivative (deriv ψ z.1) v) (liftDerivative (deriv ψ z.1) w) := by
  rw [second_fderiv_comp (graphLift_contDiffAt_two hψ) hu,
    graphLift_second_fderiv hψ,
    (graphLift_hasFDerivAt (hψ.differentiableAt (by norm_num)).hasDerivAt z.2).fderiv]

end RadialPower.ProjectionBoundaryGeometry
