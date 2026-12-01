import Mathlib

set_option autoImplicit false

noncomputable section

namespace RadialPower.LinearInverse

theorem compact_negative_gap
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {g : X → ℝ} (hg : ContinuousOn g K) (hn : ∀ x ∈ K, g x < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, g x ≤ -c := by
  by_cases hne : K.Nonempty
  · obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne hg
    refine ⟨-g x, neg_pos.mpr (hn x hx), ?_⟩
    intro y hy
    have h := hmax hy
    change g y ≤ g x at h
    simpa only [neg_neg] using h
  · refine ⟨1, by norm_num, ?_⟩
    intro x hx
    exact (hne ⟨x, hx⟩).elim

theorem scalar_block_stability
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {c a : ℝ} (hc : 0 < c) (ha : a ≤ -c)
    (A : E →L[ℝ] E)
    (hA : ‖A-a • ContinuousLinearMap.id ℝ E‖ ≤ c/2) :
    (∀ x : E, (c/2)*‖x‖ ≤ ‖A x‖) ∧ Function.Bijective A ∧
      ∀ y : E, ∃! x : E, A x=y ∧ ‖x‖ ≤ (2/c)*‖y‖ := by
  have ha0 : a ≤ 0 := by linarith
  have hcoerc : ∀ x : E, (c / 2) * ‖x‖ ≤ ‖A x‖ := by
    intro x
    have hpert : ‖A x - a • x‖ ≤ (c / 2) * ‖x‖ := by
      calc
        ‖A x - a • x‖ ≤
            ‖A - a • ContinuousLinearMap.id ℝ E‖ * ‖x‖ := by
          simpa only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
            using (A - a • ContinuousLinearMap.id ℝ E).le_opNorm x
        _ ≤ (c / 2) * ‖x‖ :=
          mul_le_mul_of_nonneg_right hA (norm_nonneg x)
    have htri : ‖a • x‖ ≤ ‖a • x - A x‖ + ‖A x‖ := by
      simpa only [sub_zero] using
        norm_sub_le_norm_sub_add_norm_sub (a • x) (A x) (0 : E)
    rw [norm_sub_rev] at htri
    have hscalar : c * ‖x‖ ≤ ‖a • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos ha0]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)
    linarith
  have hinj : Function.Injective A := by
    intro x z hxz
    have hzero : A (x - z) = 0 := by
      rw [map_sub, hxz, sub_self]
    have hbound := hcoerc (x - z)
    rw [hzero, norm_zero] at hbound
    have hnorm : ‖x - z‖ = 0 := by
      have hn := norm_nonneg (x - z)
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  have hsurj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hinj
  refine ⟨hcoerc, ⟨hinj, hsurj⟩, ?_⟩
  intro y
  obtain ⟨x, hx⟩ := hsurj y
  refine ⟨x, ⟨hx, ?_⟩, ?_⟩
  · have hbound := hcoerc x
    rw [hx] at hbound
    have hdiv : ‖x‖ ≤ (2 * ‖y‖) / c := by
      apply (le_div_iff₀ hc).2
      nlinarith
    simpa only [div_mul_eq_mul_div] using hdiv
  · intro z hz
    exact hinj (hz.1.trans hx.symm)

end RadialPower.LinearInverse
