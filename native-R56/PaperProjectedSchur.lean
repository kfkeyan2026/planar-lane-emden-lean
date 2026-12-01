import PaperSchurApproximation
import PaperCompactCompression
import PaperRelativeIndex
import PaperReverseSchur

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
private theorem positive_coercive (C : H →L[ℝ] H)
    (hC : ∀ x, 0 ≤ inner ℝ (C x) x) :
    IsCoercive ((innerSL ℝ).comp (1+C)) := by
  refine ⟨1,zero_lt_one,?_⟩
  intro x
  change 1*‖x‖*‖x‖ ≤ inner ℝ (x+C x) x
  rw [one_mul,inner_add_left,real_inner_self_eq_norm_sq]
  nlinarith only [hC x]

def positiveEquiv (C : H →L[ℝ] H) (hC : ∀ x, 0 ≤ inner ℝ (C x) x) :
    H ≃L[ℝ] H := (positive_coercive C hC).continuousLinearEquivOfBilin

theorem positiveEquiv_apply (C : H →L[ℝ] H) (hC : ∀ x, 0 ≤ inner ℝ (C x) x) (x : H) :
    positiveEquiv C hC x=x+C x := by
  apply ext_inner_right ℝ
  intro y
  exact (positive_coercive C hC).continuousLinearEquivOfBilin_apply x y

theorem positiveEquiv_unit (C : H →L[ℝ] H) (hC : ∀ x, 0 ≤ inner ℝ (C x) x) :
    ((positiveEquiv C hC).toUnit : H →L[ℝ] H)=1+C := by
  ext x
  exact positiveEquiv_apply C hC x

def compression (U : Submodule ℝ H) [CompleteSpace U] (C : H →L[ℝ] H) : H →L[ℝ] H :=
  (U.starProjection.comp C).comp U.starProjection

omit [CompleteSpace H] in
theorem compression_nonneg (U : Submodule ℝ H) [CompleteSpace U]
    (C : H →L[ℝ] H) (hC : ∀ x, 0 ≤ inner ℝ (C x) x) (x : H) :
    0 ≤ inner ℝ (compression U C x) x := by
  change 0 ≤ inner ℝ (U.starProjection (C (U.starProjection x))) x
  have hs : inner ℝ (U.starProjection (C (U.starProjection x))) x =
      inner ℝ (C (U.starProjection x)) (U.starProjection x) :=
    U.starProjection_isSymmetric (C (U.starProjection x)) x
  rw [hs]
  exact hC (U.starProjection x)

theorem compression_selfAdjoint (U : Submodule ℝ H) [CompleteSpace U]
    (C : H →L[ℝ] H) (hC : IsSelfAdjoint C) : IsSelfAdjoint (compression U C) := by
  exact hC.conj_starProjection U

theorem compression_tendsto (U : ℕ → Submodule ℝ H) [∀ n, CompleteSpace (U n)]
    (hU : Monotone U) (hdense : ⊤ ≤ (⨆ n, U n).topologicalClosure)
    (C : H →L[ℝ] H) (hc : IsCompactOperator C) (hs : IsSelfAdjoint C) :
    Tendsto (fun n => compression (U n) C) atTop (𝓝 C) := by
  exact CompactCompression.tendsto_compact_compression
    (fun n => (U n).starProjection) C hc hs.adjoint_eq
    (fun n => (U n).starProjection_norm_le)
    (fun n => (isSelfAdjoint_starProjection (U n)).adjoint_eq)
    (fun x => Submodule.starProjection_tendsto_self U hU x hdense)

def schur (C D : H →L[ℝ] H) : H →L[ℝ] H :=
  1-C+D*Ring.inverse (1+C)*D

theorem projected_schur_tendsto (U : ℕ → Submodule ℝ H) [∀ n, CompleteSpace (U n)]
    (hU : Monotone U) (hdense : ⊤ ≤ (⨆ n, U n).topologicalClosure)
    (C D : H →L[ℝ] H) (hc : IsCompactOperator C) (hd : IsCompactOperator D)
    (hCs : IsSelfAdjoint C) (hDs : IsSelfAdjoint D)
    (hC : ∀ x, 0 ≤ inner ℝ (C x) x) :
    Tendsto (fun n => schur (compression (U n) C) (compression (U n) D))
      atTop (𝓝 (schur C D)) := by
  exact SchurApproximation.tendsto_schur _ _ C D
    (compression_tendsto U hU hdense C hc hCs)
    (compression_tendsto U hU hdense D hd hDs)
    (positiveEquiv C hC).toUnit (positiveEquiv_unit C hC)

omit [CompleteSpace H] in
/-- Any correction that factors through an orthogonal projection has the
exact identity extension on the orthogonal complement. -/
theorem form_projection_split (U : Submodule ℝ H) [CompleteSpace U]
    (T : H →L[ℝ] H) (hproj : ∀ x, T (U.starProjection x)=T x)
    (hrange : ∀ x, T x ∈ U) (x : H) :
    inner ℝ ((1+T) x) x =
      inner ℝ ((1+T) (U.starProjection x)) (U.starProjection x)+‖x-U.starProjection x‖^2 := by
  have hT := U.starProjection_inner_eq_zero x (T x) (hrange x)
  have hP := U.starProjection_inner_eq_zero x (U.starProjection x) (U.starProjection_apply_mem x)
  rw [inner_sub_left,←real_inner_comm x (T x),←real_inner_comm (U.starProjection x) (T x)] at hT
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at hP
  have hnorm : ‖x-U.starProjection x‖^2 = ‖x‖^2-‖U.starProjection x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
      ←real_inner_comm (U.starProjection x) x,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    linarith only [hP]
  change inner ℝ (x+T x) x = inner ℝ (U.starProjection x+T (U.starProjection x)) (U.starProjection x)+_
  rw [hproj,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hnorm]
  linarith only [hT]

omit [CompleteSpace H] in
theorem projected_schur_split (U : Submodule ℝ H) [CompleteSpace U]
    (C D : H →L[ℝ] H) (x : H) :
    inner ℝ (schur (compression U C) (compression U D) x) x =
      inner ℝ (schur (compression U C) (compression U D) (U.starProjection x))
        (U.starProjection x)+‖x-U.starProjection x‖^2 := by
  let S := Ring.inverse (1+compression U C)
  let T := -compression U C + compression U D*S*compression U D
  have hP (y : H) : U.starProjection (U.starProjection y)=U.starProjection y :=
    U.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem y)
  have hright (y : H) : T (U.starProjection y)=T y := by
    simp only [T,compression,add_apply,neg_apply,
      mul_apply_eq_comp,ContinuousLinearMap.comp_apply,hP]
  have hrange (y : H) : T y ∈ U := by
    apply U.add_mem
    · apply U.neg_mem
      exact U.starProjection_apply_mem _
    · exact U.starProjection_apply_mem _
  have heq : 1+T=schur (compression U C) (compression U D) := by
    dsimp [T,schur,S]
    abel
  rw [←heq]
  exact form_projection_split U T hright hrange x

omit [CompleteSpace H] in
theorem schur_correction_compact (C D : H →L[ℝ] H)
    (hC : IsCompactOperator C) (hD : IsCompactOperator D) :
    IsCompactOperator (schur C D-1 : H →L[ℝ] H) := by
  have he : schur C D-1 = -C+D.comp ((Ring.inverse (1+C)).comp D) := by
    ext x
    simp only [schur,sub_apply,add_apply,
      neg_apply,one_apply_eq_self,
      mul_apply_eq_comp,ContinuousLinearMap.comp_apply]
    abel
  rw [he]
  exact ReverseSchur.isCompactOperator_schur_correction C D _ hC hD

theorem schur_selfAdjoint (C D : H →L[ℝ] H)
    (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D) : IsSelfAdjoint (schur C D) := by
  have hS : IsSelfAdjoint (Ring.inverse (1+C)) := ((IsSelfAdjoint.one _).add hC).ringInverse
  exact ((IsSelfAdjoint.one _).sub hC).add (hS.conjugate_self hD)

/-- The finite Schur forms have eventually the same strictly negative index
as the nondegenerate limiting Schur form. All spectral gaps are derived. -/
theorem projected_schur_eventually_same_index
    (U : ℕ → Submodule ℝ H) [∀ n, FiniteDimensional ℝ (U n)]
    (hU : Monotone U) (hdense : ⊤ ≤ (⨆ n, U n).topologicalClosure)
    (C D : H →L[ℝ] H) (hc : IsCompactOperator C) (hd : IsCompactOperator D)
    (hCs : IsSelfAdjoint C) (hDs : IsSelfAdjoint D)
    (hC : ∀ x, 0 ≤ inner ℝ (C x) x)
    (hker : ∀ x, schur C D x=0 → x=0) :
    ∃ d : ℕ,
      IsGreatest (PaperRelativeIndex.negativeDimensions (fun x => inner ℝ (schur C D x) x)) d ∧
      ∀ᶠ n in atTop,
        IsGreatest (PaperRelativeIndex.negativeDimensions (fun x : U n =>
          inner ℝ (schur (compression (U n) C) (compression (U n) D) (x : H)) (x : H))) d := by
  have ht := projected_schur_tendsto U hU hdense C D hc hd hCs hDs hC
  have hs := (schur_selfAdjoint C D hCs hDs).sub (IsSelfAdjoint.one _)
  obtain ⟨d,hdF,hde⟩ := PaperRelativeIndex.eventually_same_negative_index
    (schur C D-1) (schur_correction_compact C D hc hd) (schur C D)
    (fun x => by simp only [sub_apply,one_apply_eq_self]; abel)
    (fun x y => hs.isSymmetric x y) hker
    (fun n => schur (compression (U n) C) (compression (U n) D)) ht
  refine ⟨d,hdF,?_⟩
  filter_upwards [hde] with n hn
  exact (PaperRelativeIndex.isGreatest_negativeDimensions_restricted_iff
    (U n) _ (projected_schur_split (U n) C D) d).mp hn

end PlanarArxiv.ProjectedSchur
