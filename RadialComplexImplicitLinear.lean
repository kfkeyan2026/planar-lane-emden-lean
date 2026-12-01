import RadialComplexNonlinearC1
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

theorem ComplexPotentialData.derivativeCandidate_zero_norm_half (d : ComplexPotentialData)
    (hb : ∀ r ≥ 0, Real.exp (d.base r) ≤ d.B r) :
    ‖d.derivativeCandidate 0‖ ≤ (1/2:ℝ) := by
  have hzero : ‖(0:LogProfileSpace)‖ < d.radius := by simpa only [norm_zero] using d.radius_pos
  simp only [ComplexPotentialData.derivativeCandidate,dif_pos hzero]
  apply complexVolterraCLM_norm_half
  intro r hr
  have he : d.source 0 r = Complex.exp (d.base r:ℂ) := by
    simp [ComplexPotentialData.source,profileExtend]
  rw [he,Complex.norm_exp,Complex.ofReal_re]
  exact hb r hr

theorem Solution.complexPotentialDerivatives_norm_half {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) :
    ‖(sol.complexPotentialDataU hs).derivativeCandidate 0‖ ≤ (1/2:ℝ) ∧
    ‖(sol.complexPotentialDataV hs).derivativeCandidate 0‖ ≤ (1/2:ℝ) := by
  constructor
  · apply ComplexPotentialData.derivativeCandidate_zero_norm_half
    intro r _
    change Real.exp (sol.u r) ≤ Real.exp (sol.u r)+Real.exp (sol.v r)
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · apply ComplexPotentialData.derivativeCandidate_zero_norm_half
    intro r _
    change Real.exp (sol.v r) ≤ Real.exp (sol.u r)+Real.exp (sol.v r)
    exact le_add_of_nonneg_left (Real.exp_pos _).le

abbrev ComplexProfilePair := LogProfileSpace × LogProfileSpace

def negativeOffDiagonal (A B : LogProfileSpace →L[ℂ] LogProfileSpace) :
    ComplexProfilePair →L[ℂ] ComplexProfilePair :=
  (-(B.comp (ContinuousLinearMap.snd ℂ LogProfileSpace LogProfileSpace))).prod
    (-(A.comp (ContinuousLinearMap.fst ℂ LogProfileSpace LogProfileSpace)))

theorem negativeOffDiagonal_apply (A B : LogProfileSpace →L[ℂ] LogProfileSpace)
    (y : ComplexProfilePair) : negativeOffDiagonal A B y = (-B y.2,-A y.1) := rfl

theorem negativeOffDiagonal_norm_half (A B : LogProfileSpace →L[ℂ] LogProfileSpace)
    (hA : ‖A‖ ≤ (1/2:ℝ)) (hB : ‖B‖ ≤ (1/2:ℝ)) :
    ‖negativeOffDiagonal A B‖ ≤ (1/2:ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro y
  rw [negativeOffDiagonal_apply,Prod.norm_def,norm_neg,norm_neg]
  apply max_le
  · exact (B.le_opNorm y.2).trans ((mul_le_mul_of_nonneg_right hB (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le y) (by norm_num)))
  · exact (A.le_opNorm y.1).trans ((mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le y) (by norm_num)))

theorem negativeOffDiagonal_one_sub_invertible (A B : LogProfileSpace →L[ℂ] LogProfileSpace)
    (hA : ‖A‖ ≤ (1/2:ℝ)) (hB : ‖B‖ ≤ (1/2:ℝ)) :
    (1-negativeOffDiagonal A B).IsInvertible := by
  have hsmall : ‖negativeOffDiagonal A B‖ < 1 :=
    (negativeOffDiagonal_norm_half A B hA hB).trans_lt (by norm_num)
  obtain ⟨u,hu⟩ := isUnit_one_sub_of_norm_lt_one (x := negativeOffDiagonal A B) hsmall
  exact ⟨ContinuousLinearEquiv.ofUnit u,hu⟩

/-- The actual coupled linearization at a finite-mass base solution is
invertible on the complex Banach space. No invertibility premise is used. -/
theorem Solution.actual_complex_linearization_invertible {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) :
    (1-negativeOffDiagonal ((sol.complexPotentialDataU hs).derivativeCandidate 0)
      ((sol.complexPotentialDataV hs).derivativeCandidate 0)).IsInvertible := by
  have hh := sol.complexPotentialDerivatives_norm_half hs
  exact negativeOffDiagonal_one_sub_invertible _ _ hh.1 hh.2

end RadialShooting

#print axioms RadialShooting.Solution.complexPotentialDerivatives_norm_half
#print axioms RadialShooting.negativeOffDiagonal_one_sub_invertible
#print axioms RadialShooting.Solution.actual_complex_linearization_invertible
