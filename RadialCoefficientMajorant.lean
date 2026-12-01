import RadialDecayKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology

namespace PlanarRadial

/-- Local boundedness plus a power tail gives a single continuous power
majorant. No continuity of the coefficient itself is assumed. -/
theorem global_power_majorant {a : ℝ → ℝ} {M C m : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hlocal : ∀ t ∈ Icc 0 1, a t ≤ M)
    (htail : ∀ t ≥ 1, a t ≤ C*(1+t)^(-m)) :
    0 ≤ max C (M*(2:ℝ)^m) ∧
      ∀ t ≥ 0, a t ≤ max C (M*(2:ℝ)^m)*(1+t)^(-m) := by
  refine ⟨hC.trans (le_max_left _ _),?_⟩
  intro t ht
  have ht1 : 0 < 1+t := by linarith
  by_cases h : 1 ≤ t
  · exact (htail t h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht1.le _))
  · have hsmall : t ≤ 1 := (lt_of_not_ge h).le
    have hpow : (2:ℝ)^(-m) ≤ (1+t)^(-m) :=
      Real.rpow_le_rpow_of_nonpos ht1 (by linarith) (neg_nonpos.mpr hm)
    calc
      a t ≤ M := hlocal t ⟨ht,hsmall⟩
      _ = (M*(2:ℝ)^m)*(2:ℝ)^(-m) := by
        rw [mul_assoc,←Real.rpow_add (by norm_num : (0:ℝ)<2),add_neg_cancel,Real.rpow_zero,mul_one]
      _ ≤ (M*(2:ℝ)^m)*(1+t)^(-m) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hM (Real.rpow_nonneg (by norm_num) _))
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht1.le _)

/-- The continuous majorant and its integrability are derived, rather than
imposed on the original locally bounded coefficient. -/
theorem continuous_integrable_power_majorant {a : ℝ → ℝ} {M C m : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hm : 2 < m)
    (hlocal : ∀ t ∈ Icc 0 1, a t ≤ M)
    (htail : ∀ t ≥ 1, a t ≤ C*(1+t)^(-m)) :
    ∃ b : ℝ → ℝ, ContinuousOn b (Ici 0) ∧
      (∀ t ≥ 0, 0 ≤ b t ∧ a t ≤ b t) ∧
      IntegrableOn (fun t => radialSourceWeight t*radialLogWeight t*b t) (Ioi 0) := by
  let K := max C (M*(2:ℝ)^m)
  have hK := global_power_majorant hM hC (show 0 ≤ m by linarith) hlocal htail
  refine ⟨fun t => K*(1+t)^(-m),?_,?_,radial_decay_kernel_mul_integrable hm⟩
  · apply continuousOn_const.mul
    exact (continuousOn_const.add continuousOn_id).rpow_const (fun t ht => Or.inl (by
      change 0 ≤ t at ht
      dsimp
      linarith))
  · intro t ht
    exact ⟨mul_nonneg hK.1 (Real.rpow_nonneg (by linarith) _),hK.2 t ht⟩

end PlanarRadial

#print axioms PlanarRadial.global_power_majorant
#print axioms PlanarRadial.continuous_integrable_power_majorant
