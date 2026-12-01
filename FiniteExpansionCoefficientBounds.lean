import FiniteExpansionNamedCoefficientC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem correctorMomentFamily_C1_bound_compact
    (family : ∀ s, RadialShooting.Solution s) {K : Set (ℝ×ℝ)}
    (hK : IsCompact K)
    (hparameters : ∀ p ∈ K, 0 < p.1 ∧ p.2 ∈ finiteMassParameters family) :
    ∃ B : ℝ, 0 < B ∧ ∀ p ∈ K,
      ‖correctorMomentFamily family p.1 p.2‖+
        ‖deriv (correctorMomentFamily family p.1) p.2‖ ≤ B := by
  let f : ℝ×ℝ → (ℝ×ℝ)×(ℝ×ℝ) := fun p => correctorMomentFamily family p.1 p.2
  have hc : ContinuousOn (fun p => ‖f p‖+‖lastParameterPartial f p‖) K := by
    intro p hp
    have hf := correctorMomentFamily_joint_contDiffAt family
      (hparameters p hp).2 (hparameters p hp).1 1
    have hd := lastParameterPartial_contDiffAt (F := f) 0 hf
    exact (hf.continuousAt.norm.add hd.continuousAt.norm).continuousWithinAt
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨|C|+1,by positivity,?_⟩
  intro p hp
  have hh := hC p hp
  have hn : 0 ≤ ‖f p‖+‖lastParameterPartial f p‖ := by positivity
  rw [Real.norm_of_nonneg hn] at hh
  exact hh.trans (by linarith [le_abs_self C])

def coefficientC1Distance (family : ∀ s, RadialShooting.Solution s) (p : ℝ×ℝ) (ρ : ℝ) : ℝ :=
  ‖finiteCoefficientMap ρ p.1 p.2-entireCoefficientMap family p.2‖+
    ‖deriv (finiteCoefficientMap ρ p.1) p.2-deriv (entireCoefficientMap family) p.2‖

theorem coefficientC1Distance_le_remainder
    (family : ∀ s, RadialShooting.Solution s) (p : ℝ×ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    coefficientC1Distance family p ρ ≤ coefficientC1Remainder family p ρ+
      ρ*(‖correctorMomentFamily family p.1 p.2‖+
        ‖deriv (correctorMomentFamily family p.1) p.2‖) := by
  have hnorm (a c : (ℝ×ℝ)×(ℝ×ℝ)) :
      ‖a‖ ≤ ‖a-ρ•c‖+ρ*‖c‖ := by
    have h := norm_add_le (a-ρ•c) (ρ•c)
    simpa [sub_add_cancel,norm_smul,Real.norm_of_nonneg hρ] using h
  have h₁ := hnorm (finiteCoefficientMap ρ p.1 p.2-entireCoefficientMap family p.2)
    (correctorMomentFamily family p.1 p.2)
  have h₂ := hnorm (deriv (finiteCoefficientMap ρ p.1) p.2-
    deriv (entireCoefficientMap family) p.2) (deriv (correctorMomentFamily family p.1) p.2)
  unfold coefficientC1Distance coefficientC1Remainder
  nlinarith

/-- One common range and constants control the actual named masses and tail
constants in C1 on the full compact ratio/central-value rectangle. -/
theorem ExpansionParameterInterval.uniform_coefficient_C1_expansion
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) :
    ∃ δ C D : ℝ, 0 < δ ∧ 0 < C ∧ 0 < D ∧
      ∀ κ ∈ Icc k₀ k₁, ∀ s ∈ Icc l u, ∀ ρ ∈ Ioc 0 δ,
        1 < 1/ρ ∧ 1 < κ/ρ ∧
        DifferentiableAt ℝ (finiteCoefficientMap ρ κ) s ∧
        coefficientC1Remainder globalSolution (κ,s) ρ ≤ C*ρ^2 ∧
        coefficientC1Distance globalSolution (κ,s) ρ ≤ D*ρ := by
  obtain ⟨δ,C,hδ,hC,hbound⟩ := hJ.uniform_named_coefficient_C1_remainder hk₀
  obtain ⟨B,hB,hcoeff⟩ := correctorMomentFamily_C1_bound_compact globalSolution
    (K := Icc k₀ k₁ ×ˢ Icc l u) (isCompact_Icc.prod isCompact_Icc)
    (fun p hp => ⟨hk₀.trans_le hp.1.1,hJ.finite hp.2⟩)
  refine ⟨min δ 1,C,C+B,lt_min hδ (by norm_num),hC,add_pos hC hB,?_⟩
  intro κ hκ s hs ρ hρ
  obtain ⟨hp,hq,hf,hR⟩ := hbound κ hκ s hs ρ ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩
  refine ⟨hp,hq,hf,hR,?_⟩
  have hD := coefficientC1Distance_le_remainder globalSolution (κ,s) hρ.1.le
  have hB' := hcoeff (κ,s) ⟨hκ,hs⟩
  have hρ1 : ρ ≤ 1 := hρ.2.trans (min_le_right _ _)
  have hsq : ρ^2 ≤ ρ := by nlinarith [hρ.1]
  have hCρ := mul_le_mul_of_nonneg_left hsq hC.le
  have hBρ := mul_le_mul_of_nonneg_left hB' hρ.1.le
  nlinarith

end RadialPower

#print axioms RadialPower.correctorMomentFamily_C1_bound_compact
#print axioms RadialPower.ExpansionParameterInterval.uniform_coefficient_C1_expansion

