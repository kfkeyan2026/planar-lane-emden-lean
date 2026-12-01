import PaperBasisIndex

set_option autoImplicit false
noncomputable section
open Filter
namespace PlanarArxiv.ProjectedSchur
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem symmetric_hessian_rotation (A B : H →L[ℝ] H)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (s t : H) :
    physicalHessian A B (normalizedRotation (s,t))=
      rotatedHessian ((1/2:ℝ) • (A+B)) ((1/2:ℝ) • (B-A)) s t :=
  physical_hessian_rotation A B
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hA)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hB) s t

theorem symmetric_square_completion (C D : H →L[ℝ] H)
    (hC : C.IsSymmetric) (hD : D.IsSymmetric)
    (hc : ∀ x, 0 ≤ inner ℝ (C x) x) (s t : H) :
    rotatedHessian C D s t=inner ℝ (schur C D s) s-
      inner ℝ ((1+C) (t+Ring.inverse (1+C) (D s))) (t+Ring.inverse (1+C) (D s)) :=
  schur_square_completion C D
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hC)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hD) hc s t

/-- A symmetry-only interface avoids expanding the concrete adjoint instances
when this generic index theorem is applied to Sobolev quotient spaces. -/
theorem symmetric_basis_index (basis : HilbertBasis ℕ ℝ H)
    (A B : H →L[ℝ] H) (ha : IsCompactOperator A) (hb : IsCompactOperator B)
    (hAs : A.IsSymmetric) (hBs : B.IsSymmetric)
    (hA : ∀ x, 0 ≤ inner ℝ (A x) x) (hB : ∀ x, 0 ≤ inner ℝ (B x) x)
    (hker : ∀ x, schur ((1/2:ℝ) • (A+B)) ((1/2:ℝ) • (B-A)) x=0 → x=0) :
    ∃ d : ℕ,
      IsGreatest (PaperRelativeIndex.negativeDimensions (fun x =>
        inner ℝ (schur ((1/2:ℝ) • (A+B)) ((1/2:ℝ) • (B-A)) x) x)) d ∧
      ∀ᶠ n in atTop,
        IsGreatest (PaperRelativeIndex.negativeDimensions
          (fun z : PublicHilbertExhaustion.U basis n × PublicHilbertExhaustion.U basis n =>
            physicalHessian A B (z.1,z.2))) (n+d) :=
  basis_hessian_relative_index basis A B ha hb
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hAs)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hBs) hA hB hker

end PlanarArxiv.ProjectedSchur
