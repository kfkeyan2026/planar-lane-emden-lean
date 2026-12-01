import SharpOddDiskSchauder
import SharpHolderLinearComposition
import Mathlib.Tactic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped NNReal

namespace RadialPower.SharpSchauder

open DifferentialGeometry.Analysis.Schauder

private theorem hessianPairEvaluation_bound (v w : Complex)
    (H : ContinuousMultilinearMap Real (fun _ : Fin 2 => Complex) Real) :
    ‖H ![v, w]‖ ≤ (‖v‖ * ‖w‖) * ‖H‖ := by
  calc
    ‖H ![v, w]‖ ≤ ‖H‖ * (‖v‖ * ‖w‖) := by
      simpa only [Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] using H.le_opNorm ![v, w]
    _ = (‖v‖ * ‖w‖) * ‖H‖ := mul_comm _ _

def hessianPairEvaluation (v w : Complex) :
    (ContinuousMultilinearMap Real (fun _ : Fin 2 => Complex) Real) →L[Real] Real :=
  (show
    (ContinuousMultilinearMap Real (fun _ : Fin 2 => Complex) Real) →ₗ[Real] Real
    from
    { toFun := fun H => H ![v, w]
      map_add' := by
        intro H K
        rfl
      map_smul' := by
        intro a H
        rfl }).mkContinuous (‖v‖ * ‖w‖)
          (fun H => hessianPairEvaluation_bound v w H)

@[simp]
theorem hessianPairEvaluation_apply (v w : Complex)
    (H : ContinuousMultilinearMap Real (fun _ : Fin 2 => Complex) Real) :
    hessianPairEvaluation v w H = H ![v, w] := rfl

theorem hessianPairEvaluation_norm_le (v w : Complex) :
    ‖hessianPairEvaluation v w‖ ≤ ‖v‖ * ‖w‖ := by
  apply (hessianPairEvaluation v w).opNorm_le_bound
    (mul_nonneg (norm_nonneg v) (norm_nonneg w))
  intro H
  exact hessianPairEvaluation_bound v w H

def oddDiskScalarHessianCLM {alpha : NNReal} {S R r : Real}
    (ha : 0 < alpha) (ha1 : alpha < 1)
    (hR : 0 < R) (hr : 0 < r) (hrR : r < R)
    (v w : Complex) :
    FlatHolderData alpha S →L[Real]
      BoundedHolderSpace (X := flatHalfDisk r) (F := Real) alpha :=
  (holderPostcomposition (hessianPairEvaluation v w)).comp
    (oddDiskHessianCLM ha ha1 hR hr hrR)

@[simp]
theorem oddDiskScalarHessianCLM_apply {alpha : NNReal} {S R r : Real}
    (ha : 0 < alpha) (ha1 : alpha < 1)
    (hR : 0 < R) (hr : 0 < r) (hrR : r < R)
    (v w : Complex) (f : FlatHolderData alpha S)
    (x : flatHalfDisk r) :
    oddDiskScalarHessianCLM ha ha1 hR hr hrR v w f x =
      iteratedFDerivWithin Real 2
        (oddDiskComplexPotential ha ha1 hR f)
        {z : Complex | 0 ≤ z.im} x ![v, w] := by
  simp only [oddDiskScalarHessianCLM, ContinuousLinearMap.comp_apply,
    holderPostcomposition_apply, hessianPairEvaluation_apply,
    oddDiskHessianCLM_apply]

theorem oddDiskScalarHessianCLM_norm_le {alpha : NNReal} {S R r : Real}
    (ha : 0 < alpha) (ha1 : alpha < 1)
    (hR : 0 < R) (hr : 0 < r) (hrR : r < R)
    (v w : Complex) :
    ‖oddDiskScalarHessianCLM (S := S) ha ha1 hR hr hrR v w‖ ≤
      2 * (‖v‖ * ‖w‖) *
        ‖oddDiskHessianCLM (S := S) ha ha1 hR hr hrR‖ := by
  unfold oddDiskScalarHessianCLM
  calc
    ‖(holderPostcomposition (hessianPairEvaluation v w)).comp
        (oddDiskHessianCLM ha ha1 hR hr hrR)‖ ≤
        ‖holderPostcomposition (X := flatHalfDisk r) (α := alpha)
          (hessianPairEvaluation v w)‖ *
          ‖oddDiskHessianCLM (S := S) ha ha1 hR hr hrR‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (2 * ‖hessianPairEvaluation v w‖) *
          ‖oddDiskHessianCLM (S := S) ha ha1 hR hr hrR‖ :=
      mul_le_mul_of_nonneg_right
        (holderPostcomposition_norm_le
          (X := flatHalfDisk r) (α := alpha)
          (hessianPairEvaluation v w))
        (norm_nonneg (oddDiskHessianCLM (S := S) ha ha1 hR hr hrR))
    _ ≤ (2 * (‖v‖ * ‖w‖)) *
          ‖oddDiskHessianCLM (S := S) ha ha1 hR hr hrR‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (hessianPairEvaluation_norm_le v w) (by norm_num))
        (norm_nonneg (oddDiskHessianCLM (S := S) ha ha1 hR hr hrR))

end RadialPower.SharpSchauder
