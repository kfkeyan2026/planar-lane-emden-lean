import PaperHessianRotation

set_option linter.deprecated false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Filter ContinuousLinearMap
open scoped Topology
namespace PlanarArxiv.ProjectedSchur
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem compression_pair (U : Submodule ℝ H) [CompleteSpace U]
    (A : H →L[ℝ] H) (x y : H) (hx : x ∈ U) (hy : y ∈ U) :
    inner ℝ (compression U A x) y=inner ℝ (A x) y := by
  have hPx : U.starProjection x=x := U.starProjection_eq_self_iff.mpr hx
  have hPy : U.starProjection y=y := U.starProjection_eq_self_iff.mpr hy
  change inner ℝ (U.starProjection (A (U.starProjection x))) y=_
  rw [hPx]
  have hs : inner ℝ (U.starProjection (A x)) y=inner ℝ (A x) (U.starProjection y) :=
    U.starProjection_isSymmetric (A x) y
  rw [hs,hPy]

omit [CompleteSpace H] in
theorem rotated_compression_restriction (U : Submodule ℝ H) [CompleteSpace U]
    (C D : H →L[ℝ] H) (s t : U) :
    rotatedHessian (compression U C) (compression U D) s t=rotatedHessian C D s t := by
  simp only [rotatedHessian,compression_pair U C s s s.property s.property,
    compression_pair U C t t t.property t.property,compression_pair U D s t s.property t.property]

theorem physical_finite_coordinates (U : Submodule ℝ H) [CompleteSpace U]
    (A B : H →L[ℝ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    PaperRelativeIndex.negativeDimensions (fun z : U × U => physicalHessian A B (z.1,z.2))=
      PaperRelativeIndex.negativeDimensions (fun z : U × U =>
        rotatedHessian (compression U ((1/2:ℝ) • (A+B)))
          (compression U ((1/2:ℝ) • (B-A))) z.1 z.2) := by
  let q := fun z : U × U => physicalHessian A B (z.1,z.2)
  have he := negativeDimensions_equiv (normalizedRotation (H := U)) q (by simp [q,physicalHessian])
  change PaperRelativeIndex.negativeDimensions q=_
  rw [←he]
  congr 1
  funext z
  change physicalHessian A B (normalizedRotation (H := H) ((z.1 : H),(z.2 : H)))=_
  rw [physical_hessian_rotation A B hA hB,rotated_compression_restriction]

omit [CompleteSpace H] in
theorem average_nonneg (A B : H →L[ℝ] H)
    (hA : ∀ x, 0 ≤ inner ℝ (A x) x) (hB : ∀ x, 0 ≤ inner ℝ (B x) x) (x : H) :
    0 ≤ inner ℝ (((1/2:ℝ) • (A+B)) x) x := by
  have := hA x
  have := hB x
  simp only [smul_apply,add_apply,inner_smul_left,inner_add_left,RCLike.conj_to_real]
  positivity

/-- The actual Hessian restricted to each finite subspace has eventually
exactly dim(U n) plus the limiting Schur negative index. -/
theorem hessian_galerkin_relative_index
    (U : ℕ → Submodule ℝ H) [∀ n, FiniteDimensional ℝ (U n)]
    (hU : Monotone U) (hdense : ⊤ ≤ (⨆ n, U n).topologicalClosure)
    (A B : H →L[ℝ] H) (ha : IsCompactOperator A) (hb : IsCompactOperator B)
    (hAs : IsSelfAdjoint A) (hBs : IsSelfAdjoint B)
    (hA : ∀ x, 0 ≤ inner ℝ (A x) x) (hB : ∀ x, 0 ≤ inner ℝ (B x) x)
    (hker : ∀ x, schur ((1/2:ℝ) • (A+B)) ((1/2:ℝ) • (B-A)) x=0 → x=0) :
    ∃ d : ℕ,
      IsGreatest (PaperRelativeIndex.negativeDimensions (fun x =>
        inner ℝ (schur ((1/2:ℝ) • (A+B)) ((1/2:ℝ) • (B-A)) x) x)) d ∧
      ∀ᶠ n in atTop,
        IsGreatest (PaperRelativeIndex.negativeDimensions (fun z : U n × U n =>
          physicalHessian A B (z.1,z.2))) (Module.finrank ℝ (U n)+d) := by
  let C := (1/2:ℝ) • (A+B)
  let D := (1/2:ℝ) • (B-A)
  have hc : IsCompactOperator C := (ha.add hb).smul (1/2:ℝ)
  have hd : IsCompactOperator D := (hb.sub ha).smul (1/2:ℝ)
  have hhalf : IsSelfAdjoint (1/2:ℝ) := by simp [IsSelfAdjoint]
  have hCs : IsSelfAdjoint C := hhalf.smul (hAs.add hBs)
  have hDs : IsSelfAdjoint D := hhalf.smul (hBs.sub hAs)
  have hC := average_nonneg A B hA hB
  obtain ⟨d,hdF,hdi⟩ := projected_schur_eventually_same_index U hU hdense C D hc hd hCs hDs hC hker
  refine ⟨d,hdF,?_⟩
  filter_upwards [hdi] with n hn
  have hindex := finite_rotated_hessian_index (U n) C D hCs hDs hC hn
  rwa [physical_finite_coordinates (U n) A B hAs hBs]

end PlanarArxiv.ProjectedSchur
