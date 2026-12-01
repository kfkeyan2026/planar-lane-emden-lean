import ConstructedNondegenerateMomentCLM

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace RadialPower.TubeModulation

theorem finite_operator_norm_of_entries
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) {e : ℝ} (he : 0 ≤ e)
    (hA : ∀ μ ν, |A (Pi.single ν 1) μ| ≤ e) :
    ‖A‖ ≤ (Fintype.card ι : ℝ) * e := by
  have hc : 0 ≤ (Fintype.card ι : ℝ) * e :=
    mul_nonneg (Nat.cast_nonneg _) he
  refine ContinuousLinearMap.opNorm_le_bound A hc ?_
  intro t
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg t))).2 ?_
  intro μ
  rw [RadialPower.ConstructedNondegenerate.native_linear_map_matrix A t μ]
  calc
    ‖∑ ν, A (Pi.single ν 1) μ * t ν‖
        ≤ ∑ ν, ‖A (Pi.single ν 1) μ * t ν‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ν : ι, e * ‖t‖ := by
      refine Finset.sum_le_sum ?_
      intro ν _
      rw [norm_mul]
      exact mul_le_mul
        (by simpa only [Real.norm_eq_abs] using hA μ ν)
        (norm_le_pi_norm t ν)
        (norm_nonneg (t ν))
        he
    _ = ((Fintype.card ι : ℝ) * e) * ‖t‖ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem finite_operator_error_of_entries
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) {g e : ℝ} (he : 0 ≤ e)
    (hA : ∀ μ ν, |A (Pi.single ν 1) μ - (if μ = ν then g else 0)| ≤ e) :
    ‖A - g • ContinuousLinearMap.id ℝ (ι → ℝ)‖ ≤ (Fintype.card ι : ℝ) * e := by
  apply finite_operator_norm_of_entries
    (A - g • ContinuousLinearMap.id ℝ (ι → ℝ)) he
  intro μ ν
  change |A (Pi.single ν 1) μ - g * ((Pi.single ν (1 : ℝ) : ι → ℝ) μ)| ≤ e
  by_cases h : μ = ν
  · subst μ
    simpa using hA ν ν
  · have hs : ((Pi.single ν (1 : ℝ) : ι → ℝ) μ) = 0 := by
      simp_all
    rw [hs, mul_zero, sub_zero]
    simpa only [if_neg h, sub_zero] using hA μ ν

end RadialPower.TubeModulation
