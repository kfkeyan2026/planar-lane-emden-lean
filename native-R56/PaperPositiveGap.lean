import Mathlib
import PaperSpectralGap

set_option linter.deprecated false
open scoped InnerProductSpace
open ContinuousLinearMap

namespace PlanarArxiv.PaperPositiveGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem inner_le_opNorm_mul_sq
    (A : H →L[ℝ] H) (x : H) :
    ⟪A x, x⟫_ℝ ≤ ‖A‖ * ‖x‖ ^ 2 := by
  calc
    ⟪A x, x⟫_ℝ ≤ ‖A x‖ * ‖x‖ := real_inner_le_norm _ _
    _ ≤ (‖A‖ * ‖x‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg x)
    _ = ‖A‖ * ‖x‖ ^ 2 := by ring

/-- A symmetric operator with nonnegative quadratic form has its norm in
its real spectrum, provided the space is nontrivial. -/
private theorem norm_mem_spectrum_of_inner_nonneg [Nontrivial H]
    (A : H →L[ℝ] H) (hA : A.IsSymmetric)
    (hpos : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ) :
    ‖A‖ ∈ spectrum ℝ A := by
  by_contra hn
  have hr : algebraMap ℝ ℝ ‖A‖ ∈ resolventSet ℝ A := by
    simpa [spectrum] using hn
  obtain ⟨ε, hε, hbound⟩ := A.rayleighQuotient_le_of_norm_mem_resolventSet hr
  have habs (x : H) : |A.rayleighQuotient x| ≤ ‖A‖ - ε := by
    have hx : 0 ≤ A.rayleighQuotient x := by
      have h : 0 ≤ ⟪A x, x⟫_ℝ / ‖x‖ ^ 2 :=
        div_nonneg (hpos x) (sq_nonneg _)
      simpa [ContinuousLinearMap.rayleighQuotient, reApplyInnerSelf_apply] using h
    rw [abs_of_nonneg hx]
    exact hbound x
  have hle : ‖A‖ ≤ ‖A‖ - ε := by
    calc
      ‖A‖ = ⨆ x : H, |A.rayleighQuotient x| := by
        rw [A.norm_eq_iSup_rayleighQuotient hA]
      _ ≤ ‖A‖ - ε := ciSup_le habs
  linarith

variable [CompleteSpace H]

/-- The lower spectral endpoint of a compact symmetric operator gives a
coercive bound for the identity plus that operator. -/
theorem exists_positive_gap_of_compact_symmetric
    (T : H →L[ℝ] H) (hT : IsCompactOperator T) (hsym : T.IsSymmetric)
    (heig : ∀ (x : H) (lam : ℝ), x ≠ 0 → T x = lam • x → 0 < 1 + lam) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : H,
      δ * ‖x‖ ^ 2 ≤ ⟪x + T x, x⟫_ℝ := by
  rcases subsingleton_or_nontrivial H with hsub | hnontrivial
  · let : Subsingleton H := hsub
    refine ⟨1, zero_lt_one, ?_⟩
    intro x
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx]
  let : Nontrivial H := hnontrivial
  let c : ℝ := ‖T‖
  let S : H →L[ℝ] H := algebraMap ℝ (H →L[ℝ] H) c - T
  have hS_apply (x : H) : S x = c • x - T x := by
    simp [S, Algebra.algebraMap_eq_smul_one]
  have hSsym : S.IsSymmetric := by
    intro x y
    change ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ
    have hxy : ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := hsym x y
    rw [hS_apply x, hS_apply y, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hxy]
  have hSform (x : H) :
      ⟪S x, x⟫_ℝ = c * ‖x‖ ^ 2 - ⟪T x, x⟫_ℝ := by
    rw [hS_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hSpos (x : H) : 0 ≤ ⟪S x, x⟫_ℝ := by
    rw [hSform]
    exact sub_nonneg.mpr (inner_le_opNorm_mul_sq T x)
  have hSnorm := norm_mem_spectrum_of_inner_nonneg S hSsym hSpos
  let lam : ℝ := c - ‖S‖
  have hspec : lam ∈ spectrum ℝ T := by
    change ¬ IsUnit (algebraMap ℝ (H →L[ℝ] H) lam - T)
    intro hu
    have hid :
        algebraMap ℝ (H →L[ℝ] H) ‖S‖ - S =
          -(algebraMap ℝ (H →L[ℝ] H) lam - T) := by
      dsimp only [S, lam]
      rw [map_sub]
      abel
    change ¬ IsUnit (algebraMap ℝ (H →L[ℝ] H) ‖S‖ - S) at hSnorm
    exact hSnorm (hid ▸ hu.neg)
  have hδ : 0 < 1 + lam := by
    by_cases hlam : lam = 0
    · simp [hlam]
    have hv : Module.End.HasEigenvalue T.toLinearMap lam :=
      (hT.hasEigenvalue_iff_mem_spectrum hlam).2 hspec
    obtain ⟨x, hx⟩ := hv.exists_hasEigenvector
    exact heig x lam hx.2 (Module.End.mem_eigenspace_iff.mp hx.1)
  refine ⟨1 + lam, hδ, ?_⟩
  intro x
  have hbound := inner_le_opNorm_mul_sq S x
  rw [hSform] at hbound
  rw [inner_add_left, real_inner_self_eq_norm_sq]
  dsimp only [lam]
  linarith only [hbound]

theorem exists_coercive_orthogonal_split
    (K : H →L[ℝ] H) (hK : IsCompactOperator K)
    (F : H →L[ℝ] H) (hF : ∀ x, F x = x + K x)
    (hsymK : ∀ x y, ⟪K x, y⟫_ℝ = ⟪x, K y⟫_ℝ)
    (hker : ∀ x, F x = 0 → x = 0) :
    ∃ N : Submodule ℝ H, FiniteDimensional ℝ N ∧
      IsCompl N N.orthogonal ∧
      (∀ x ∈ N, F x ∈ N) ∧
      (∀ x ∈ N.orthogonal, F x ∈ N.orthogonal) ∧
      ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
        (∀ x ∈ N, ⟪F x, x⟫_ℝ ≤ -(ε * ‖x‖ ^ 2)) ∧
        (∀ x ∈ N.orthogonal, δ * ‖x‖ ^ 2 ≤ ⟪F x, x⟫_ℝ) := by
  obtain ⟨N, hfin, hN, horth, ⟨ε, hε, hneg⟩, hpositive⟩ :=
    PlanarArxiv.PaperSpectralGap.exists_negative_gap_and_positive_complement_eigenvalues
      K hK F hF hsymK hker
  let : FiniteDimensional ℝ N := hfin
  let : CompleteSpace N := FiniteDimensional.complete ℝ N
  let : CompleteSpace N.orthogonal :=
    (Submodule.isClosed_orthogonal N).completeSpace_coe
  have hKinvariant : ∀ x ∈ N.orthogonal, K x ∈ N.orthogonal := by
    intro x hx
    have hdiff : F x - x ∈ N.orthogonal := N.orthogonal.sub_mem (horth x hx) hx
    rwa [hF, add_sub_cancel_left] at hdiff
  let T : N.orthogonal →L[ℝ] N.orthogonal := K.restrict hKinvariant
  have hT : IsCompactOperator T := hK.restrict' hKinvariant
  have hKsym : K.IsSymmetric := hsymK
  have hTsym : T.IsSymmetric := hKsym.restrict_invariant hKinvariant
  have hTeig (x : N.orthogonal) (lam : ℝ) (hx : x ≠ 0)
      (he : T x = lam • x) : 0 < 1 + lam := by
    have hxH : (x : H) ≠ 0 := by
      intro hz
      exact hx (Subtype.ext hz)
    have heH : K (x : H) = lam • (x : H) :=
      congrArg (fun y : N.orthogonal => (y : H)) he
    apply hpositive (x : H) x.property hxH (1 + lam)
    rw [hF, heH, add_smul, one_smul]
  obtain ⟨δ, hδ, hpos⟩ := exists_positive_gap_of_compact_symmetric T hT hTsym hTeig
  refine ⟨N, hfin, Submodule.isCompl_orthogonal N, hN, horth,
    ε, δ, hε, hδ, hneg, ?_⟩
  intro x hx
  rw [hF]
  exact hpos ⟨x, hx⟩

end PlanarArxiv.PaperPositiveGap
