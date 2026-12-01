import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option autoImplicit false

noncomputable section

namespace RadialPower.ProjectedLinear

theorem scaled_directional_derivative_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x e : E} {c : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hc : 0 ≤ c) (he : ‖e‖ ≤ 1) :
    |c * fderiv ℝ f x e| +
        ‖fderiv ℝ (fun y => c * fderiv ℝ f y e) x‖ ≤
      c * (‖iteratedFDeriv ℝ 1 f x‖ +
        ‖iteratedFDeriv ℝ 2 f x‖) := by
  have hfd : ContDiffAt ℝ 2 (fderiv ℝ f) x :=
    hf.fderiv_right (m := 2) (by norm_num)
  have hdir : DifferentiableAt ℝ (fun y => fderiv ℝ f y e) x :=
    (hfd.differentiableAt (by norm_num)).clm_apply (differentiableAt_const e)
  have hscale :
      fderiv ℝ (fun y => c * fderiv ℝ f y e) x =
        c • fderiv ℝ (fun y => fderiv ℝ f y e) x :=
    (hdir.hasFDerivAt.const_mul c).fderiv
  have hjet :
      ‖iteratedFDeriv ℝ 1 (fun y => fderiv ℝ f y e) x‖ ≤
        ‖e‖ * ‖iteratedFDeriv ℝ 1 (fderiv ℝ f) x‖ :=
    norm_iteratedFDeriv_clm_apply_const (c := e) (x := x) hfd
      (by norm_num)
  have hsecond :
      ‖fderiv ℝ (fun y => fderiv ℝ f y e) x‖ ≤
        ‖iteratedFDeriv ℝ 2 f x‖ := by
    calc
      ‖fderiv ℝ (fun y => fderiv ℝ f y e) x‖ =
          ‖iteratedFDeriv ℝ 1 (fun y => fderiv ℝ f y e) x‖ :=
        (norm_iteratedFDeriv_one (fun y => fderiv ℝ f y e)).symm
      _ ≤ ‖e‖ * ‖iteratedFDeriv ℝ 1 (fderiv ℝ f) x‖ := hjet
      _ = ‖e‖ * ‖iteratedFDeriv ℝ 2 f x‖ := by
        rw [norm_iteratedFDeriv_fderiv]
      _ ≤ ‖iteratedFDeriv ℝ 2 f x‖ :=
        mul_le_of_le_one_left (norm_nonneg _) he
  have hfirst :
      |fderiv ℝ f x e| ≤ ‖iteratedFDeriv ℝ 1 f x‖ := by
    calc
      |fderiv ℝ f x e| = ‖fderiv ℝ f x e‖ :=
        (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ f x‖ * ‖e‖ :=
        (fderiv ℝ f x).le_opNorm e
      _ ≤ ‖fderiv ℝ f x‖ :=
        mul_le_of_le_one_right (norm_nonneg _) he
      _ = ‖iteratedFDeriv ℝ 1 f x‖ :=
        (norm_iteratedFDeriv_one f).symm
  have hfirst_scaled :
      |c * fderiv ℝ f x e| ≤ c * ‖iteratedFDeriv ℝ 1 f x‖ := by
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hfirst hc
  have hsecond_scaled :
      ‖fderiv ℝ (fun y => c * fderiv ℝ f y e) x‖ ≤
        c * ‖iteratedFDeriv ℝ 2 f x‖ := by
    rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hsecond hc
  calc
    |c * fderiv ℝ f x e| +
        ‖fderiv ℝ (fun y => c * fderiv ℝ f y e) x‖ ≤
        c * ‖iteratedFDeriv ℝ 1 f x‖ +
          c * ‖iteratedFDeriv ℝ 2 f x‖ :=
      add_le_add hfirst_scaled hsecond_scaled
    _ = c * (‖iteratedFDeriv ℝ 1 f x‖ +
        ‖iteratedFDeriv ℝ 2 f x‖) := (mul_add _ _ _).symm

end RadialPower.ProjectedLinear

#print axioms RadialPower.ProjectedLinear.scaled_directional_derivative_bound
