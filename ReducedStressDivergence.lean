import ReducedCrossStressAlgebra
import ProjectionWeakPoisson
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace BigOperators
namespace RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

def coordinatePartial (u : E → ℝ) (i : Fin 2) (x : E) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

def coordinateCrossStress (u v : E → ℝ) (i j : Fin 2) (x : E) : ℝ :=
  coordinatePartial u i x * coordinatePartial v j x +
    coordinatePartial v i x * coordinatePartial u j x -
    if i=j then ∑ k : Fin 2,coordinatePartial u k x * coordinatePartial v k x else 0

theorem coordinatePartial_contDiffAt {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (i : Fin 2) :
    ContDiffAt ℝ 1 (coordinatePartial u i) x :=
  (hu.fderiv_right (by norm_num)).clm_apply contDiffAt_const

theorem coordinatePartial_symmetric {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (i j : Fin 2) :
    coordinatePartial (coordinatePartial u i) j x =
      coordinatePartial (coordinatePartial u j) i x := by
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold coordinatePartial
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using (hu.isSymmSndFDerivAt (by norm_num)).eq
    (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

/-- Actual differentiation of the physical cross stress. The mixed
second partials cancel by symmetry of the genuine C2 Hessian. -/
theorem coordinateCrossStress_divergence {u v : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (i : Fin 2) :
    (∑ j : Fin 2,coordinatePartial (coordinateCrossStress u v i j) j x) =
      coordinatePartial u i x * Laplacian.laplacian v x +
        coordinatePartial v i x * Laplacian.laplacian u x := by
  have hdu (j : Fin 2) := (coordinatePartial_contDiffAt hu j).differentiableAt (by norm_num)
  have hdv (j : Fin 2) := (coordinatePartial_contDiffAt hv j).differentiableAt (by norm_num)
  have hsu := coordinatePartial_symmetric hu 0 1
  have hsv := coordinatePartial_symmetric hv 0 1
  rw [ProjectionWeak.laplacian_eq_coordinate_sum hu,
    ProjectionWeak.laplacian_eq_coordinate_sum hv]
  change (∑ j : Fin 2,coordinatePartial (coordinateCrossStress u v i j) j x) =
    coordinatePartial u i x * (∑ j : Fin 2,coordinatePartial (coordinatePartial v j) j x) +
    coordinatePartial v i x * (∑ j : Fin 2,coordinatePartial (coordinatePartial u j) j x)
  simp only [Fin.sum_univ_two]
  have he00 : coordinateCrossStress u v 0 0 = (fun y =>
      coordinatePartial u 0 y*coordinatePartial v 0 y-
        coordinatePartial u 1 y*coordinatePartial v 1 y) := by
    funext y
    simp [coordinateCrossStress,Fin.sum_univ_two]
    ring
  have he01 : coordinateCrossStress u v 0 1 = (fun y =>
      coordinatePartial u 0 y*coordinatePartial v 1 y+
        coordinatePartial v 0 y*coordinatePartial u 1 y) := by
    funext y
    simp [coordinateCrossStress]
  have he10 : coordinateCrossStress u v 1 0 = (fun y =>
      coordinatePartial u 0 y*coordinatePartial v 1 y+
        coordinatePartial v 0 y*coordinatePartial u 1 y) := by
    funext y
    simp [coordinateCrossStress]
    ring
  have he11 : coordinateCrossStress u v 1 1 = (fun y =>
      coordinatePartial u 1 y*coordinatePartial v 1 y-
        coordinatePartial u 0 y*coordinatePartial v 0 y) := by
    funext y
    simp [coordinateCrossStress,Fin.sum_univ_two]
    ring
  have hd00 := ((hdu 0).hasFDerivAt.mul (hdv 0).hasFDerivAt).sub
    ((hdu 1).hasFDerivAt.mul (hdv 1).hasFDerivAt)
  have hd01 := ((hdu 0).hasFDerivAt.mul (hdv 1).hasFDerivAt).add
    ((hdv 0).hasFDerivAt.mul (hdu 1).hasFDerivAt)
  have hd11 := ((hdu 1).hasFDerivAt.mul (hdv 1).hasFDerivAt).sub
    ((hdu 0).hasFDerivAt.mul (hdv 0).hasFDerivAt)
  fin_cases i
  · change fderiv ℝ (coordinateCrossStress u v 0 0) x _ +
      fderiv ℝ (coordinateCrossStress u v 0 1) x _ = _
    rw [he00,he01]
    erw [hd00.fderiv,hd01.fderiv]
    simp only [_root_.sub_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    change _ = coordinatePartial u 0 x *
      (coordinatePartial (coordinatePartial v 0) 0 x + coordinatePartial (coordinatePartial v 1) 1 x) +
      coordinatePartial v 0 x *
      (coordinatePartial (coordinatePartial u 0) 0 x + coordinatePartial (coordinatePartial u 1) 1 x)
    dsimp only [coordinatePartial] at hsu hsv ⊢
    rw [hsu,hsv]
    ring
  · change fderiv ℝ (coordinateCrossStress u v 1 0) x _ +
      fderiv ℝ (coordinateCrossStress u v 1 1) x _ = _
    rw [he10,he11]
    erw [hd01.fderiv,hd11.fderiv]
    simp only [_root_.sub_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    change _ = coordinatePartial u 1 x *
      (coordinatePartial (coordinatePartial v 0) 0 x + coordinatePartial (coordinatePartial v 1) 1 x) +
      coordinatePartial v 1 x *
      (coordinatePartial (coordinatePartial u 0) 0 x + coordinatePartial (coordinatePartial u 1) 1 x)
    dsimp only [coordinatePartial] at hsu hsv ⊢
    rw [hsu,hsv]
    ring

end RadialPower.ReducedEquations
