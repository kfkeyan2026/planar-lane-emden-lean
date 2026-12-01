import ProjectionWithinSecondChain
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section

namespace RadialPower.Residual.Spatial

private lemma scalar_fderiv_apply (F : ℝ → ℝ) (t a : ℝ) :
    fderiv ℝ F t a = deriv F t * a := by
  have h : fderiv ℝ F t a = a * deriv F t := by
    simpa only [deriv, smul_eq_mul, mul_one, one_mul] using
      (fderiv ℝ F t).map_smul a (1 : ℝ)
  exact h.trans (mul_comm a (deriv F t))

private lemma scalar_second_apply (F : ℝ → ℝ) (t a b : ℝ) :
    iteratedFDeriv ℝ 2 F t ![a, b] =
      deriv (deriv F) t * a * b := by
  have htwo : iteratedDeriv 2 F = deriv (deriv F) := by
    calc
      iteratedDeriv 2 F = deriv (iteratedDeriv 1 F) :=
        iteratedDeriv_succ
      _ = deriv (deriv F) := by rw [iteratedDeriv_one]
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  simp [Fin.prod_univ_two, smul_eq_mul, htwo]
  ring

theorem scalar_composition_second_direction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → ℝ} {u : E → ℝ}
    (hF : ContDiff ℝ 2 F) (hu : ContDiff ℝ 2 u)
    (x v w : E) :
    iteratedFDeriv ℝ 2 (fun y => F (u y)) x ![v,w] =
      deriv F (u x) * (iteratedFDeriv ℝ 2 u x ![v,w]) +
        deriv (deriv F) (u x) * (fderiv ℝ u x v) *
          (fderiv ℝ u x w) := by
  have hchain :
      iteratedFDeriv ℝ 2 (fun y => F (u y)) x ![v,w] =
        fderiv ℝ F (u x) (iteratedFDeriv ℝ 2 u x ![v,w]) +
          iteratedFDeriv ℝ 2 F (u x)
            ![fderiv ℝ u x v, fderiv ℝ u x w] := by
    simpa only [iteratedFDerivWithin_univ, fderivWithin_univ,
      Function.comp_def] using
      (RadialPower.ProjectionBoundaryRegularity.ClassicalBridge.iteratedFDerivWithin_two_comp
        (S := Set.univ) (T := Set.univ)
        (f := u) (g := F)
        uniqueDiffOn_univ uniqueDiffOn_univ
        hu.contDiffOn hF.contDiffOn
        (by intro y _; exact Set.mem_univ (u y))
        (x := x) (Set.mem_univ x) v w)
  rw [hchain, scalar_fderiv_apply, scalar_second_apply]

end RadialPower.Residual.Spatial
