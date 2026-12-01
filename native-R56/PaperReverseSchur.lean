import Mathlib
import PDELib.Operators.FiniteModeBounds

set_option linter.deprecated false
namespace PlanarArxiv.ReverseSchur

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A single finite bound applies to every subspace on which the quadratic
form of `I + K` is nonpositive. This includes every strictly negative
subspace. -/
theorem uniform_finrank_nonpositive_of_compact
    (K : E →L[ℝ] E) (hK : IsCompactOperator K)
    (F : E →L[ℝ] E) (hF : ∀ x, F x = x + K x) :
    ∃ N : ℕ, ∀ V : Submodule ℝ E,
      (∀ x ∈ V, ⟪F x, x⟫_ℝ ≤ 0) →
      FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ N := by
  obtain ⟨N, hN⟩ :=
    PDELib.Operators.FiniteModeBounds.uniform_dimension_near_compact
      K hK (δ := 0) (c := 1) (by norm_num)
  refine ⟨N, fun V hV => hN K (by simp) V ?_⟩
  intro x hx
  have hform := hV x hx
  rw [hF x, inner_add_left, real_inner_self_eq_norm_sq, pow_two] at hform
  have hcs : -⟪K x, x⟫_ℝ ≤ ‖K x‖ * ‖x‖ := by
    simpa only [inner_neg_left, norm_neg] using
      (real_inner_le_norm (-(K x)) x)
  have hmul : ‖x‖ * ‖x‖ ≤ ‖K x‖ * ‖x‖ := by
    linarith only [hform, hcs]
  rw [one_mul]
  by_contra! hlt
  have hpos : 0 < ‖x‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_right hlt hpos)

/-- The Schur correction is compact for every bounded middle operator `S`. -/
theorem isCompactOperator_schur_correction
    (Tc Td S : E →L[ℝ] E)
    (hTc : IsCompactOperator Tc) (hTd : IsCompactOperator Td) :
    IsCompactOperator (-Tc + Td.comp (S.comp Td) : E →L[ℝ] E) := by
  have hSTd : IsCompactOperator (S.comp Td) := hTd.clm_comp S
  have hTdSTd : IsCompactOperator (Td.comp (S.comp Td)) := hSTd.clm_comp Td
  exact hTc.neg.add hTdSTd

/-- Lemma 5.25 for the reduced Schur operator, with `S` the bounded inverse
in the application. The bound is independent of the subspace. -/
theorem uniform_finrank_nonpositive_schur
    (Tc Td S : E →L[ℝ] E)
    (hTc : IsCompactOperator Tc) (hTd : IsCompactOperator Td) :
    ∃ N : ℕ, ∀ V : Submodule ℝ E,
      (∀ x ∈ V, ⟪x - Tc x + Td (S (Td x)), x⟫_ℝ ≤ 0) →
      FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ N := by
  let K : E →L[ℝ] E := -Tc + Td.comp (S.comp Td)
  have hK : IsCompactOperator K :=
    isCompactOperator_schur_correction Tc Td S hTc hTd
  obtain ⟨N, hN⟩ :=
    uniform_finrank_nonpositive_of_compact K hK
      (ContinuousLinearMap.id ℝ E + K) (fun _ => rfl)
  refine ⟨N, fun V hV => hN V ?_⟩
  intro x hx
  change ⟪x + (-Tc x + Td (S (Td x))), x⟫_ℝ ≤ 0
  simpa only [sub_eq_add_neg, add_assoc] using hV x hx

end PlanarArxiv.ReverseSchur
