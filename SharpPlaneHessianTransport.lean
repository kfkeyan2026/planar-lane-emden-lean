import SharpOddDiskH2
import NonlinearClassicalHessianLp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set
open scoped ContDiff

namespace RadialPower.SharpSchauder

open SignedGreen

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem planeComplex_hessian_transport
    (P : E → ℝ) (x : E) (v w : ℂ) :
    iteratedFDeriv ℝ 2 (P ∘ planeComplex.symm) (planeComplex x) ![v, w] =
      iteratedFDeriv ℝ 2 P x
        ![planeComplex.symm v, planeComplex.symm w] := by
  let g : ℂ ≃L[ℝ] E := planeComplex.symm.toContinuousLinearEquiv
  have h :=
    g.iteratedFDerivWithin_comp_right P
      (s := Set.univ) uniqueDiffOn_univ
      (x := planeComplex x) (Set.mem_univ _) 2
  rw [Set.preimage_univ, iteratedFDerivWithin_univ,
    iteratedFDerivWithin_univ] at h
  have hg : g (planeComplex x) = x :=
    planeComplex.symm_apply_apply x
  rw [hg] at h
  have he := congrArg
    (fun B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ =>
      B ![v, w]) h
  calc
    iteratedFDeriv ℝ 2 (P ∘ planeComplex.symm) (planeComplex x) ![v, w] =
        ((iteratedFDeriv ℝ 2 P x).compContinuousLinearMap
          (fun _ : Fin 2 => g.toContinuousLinearMap)) ![v, w] := he
    _ = iteratedFDeriv ℝ 2 P x
        ![planeComplex.symm v, planeComplex.symm w] := by
      rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
      congr 1
      funext i
      fin_cases i <;> rfl

theorem planeComplex_symm_one :
    planeComplex.symm (1 : ℂ) = EuclideanSpace.single 0 1 := by
  apply planeComplex.injective
  rw [planeComplex.apply_symm_apply]
  change (1 : ℂ) =
    Complex.orthonormalBasisOneI.repr.symm (EuclideanSpace.single 0 1)
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  simp [EuclideanSpace.single]

theorem planeComplex_symm_I :
    planeComplex.symm Complex.I = EuclideanSpace.single 1 1 := by
  apply planeComplex.injective
  rw [planeComplex.apply_symm_apply]
  change Complex.I =
    Complex.orthonormalBasisOneI.repr.symm (EuclideanSpace.single 1 1)
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  simp [EuclideanSpace.single]

theorem planeComplex_within_hessian_transport
    {P : E → ℝ} {x : E}
    (hx : 0 < x 1)
    (hc : ContDiffAt ℝ 2 (P ∘ planeComplex.symm) (planeComplex x))
    (v w : ℂ) :
    iteratedFDerivWithin ℝ 2 (P ∘ planeComplex.symm)
        {z : ℂ | 0 ≤ z.im} (planeComplex x) ![v, w] =
      iteratedFDeriv ℝ 2 P x
        ![planeComplex.symm v, planeComplex.symm w] := by
  have hmem : planeComplex x ∈ {z : ℂ | 0 ≤ z.im} := by
    change 0 ≤ (Complex.orthonormalBasisOneI.repr.symm x).im
    rw [Complex.orthonormalBasisOneI_repr_symm_apply]
    simpa using hx.le
  rw [iteratedFDerivWithin_eq_iteratedFDeriv
    complex_upper_uniqueDiff hc hmem]
  exact planeComplex_hessian_transport P x v w

end RadialPower.SharpSchauder
