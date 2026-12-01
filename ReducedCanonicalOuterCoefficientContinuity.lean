import ReducedCanonicalOuterCoefficients

set_option autoImplicit false
noncomputable section
open Set
namespace RadialPower.ReducedEquations
open Matching ProjectedLinear

/-- The literal outer coefficients are continuous on the genuine positive parameter domain. -/
theorem canonical_outer_coefficients_continuousOn :
    ContinuousOn canonicalOuterCoefficientU (Ioi 0) ∧
      ContinuousOn canonicalOuterCoefficientV (Ioi 0) := by
  have hB:ContinuousOn radialB (Ioi 0) := by
    have he:EqOn radialB (fun κ:ℝ=>2*(1+1/κ)) (Ioi 0) :=
      fun κ hκ=>(canonical_masses_closed_form hκ).2
    apply ContinuousOn.congr _ he
    exact continuousOn_const.mul (continuousOn_const.add
      (continuousOn_const.div continuousOn_id (fun κ hκ=>ne_of_gt hκ)))
  have hD:ContinuousOn (fun κ:ℝ=>1+κ) (Ioi 0) :=continuousOn_const.add continuousOn_id
  have hn:∀κ∈Ioi (0:ℝ),1+κ≠0:=fun κ hκ=>by
    change 0<κ at hκ
    linarith
  exact ⟨(continuousOn_const.mul hB).mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.div hD hn)),
    (continuousOn_const.mul hB).mul (Real.continuous_exp.comp_continuousOn (continuousOn_id.div hD hn))⟩

theorem canonical_outer_coefficients_continuousOn_compact {k₀ k₁:ℝ} (hk₀:0<k₀) :
    ContinuousOn canonicalOuterCoefficientU (Icc k₀ k₁) ∧
      ContinuousOn canonicalOuterCoefficientV (Icc k₀ k₁) := by
  have hs:Icc k₀ k₁⊆Ioi 0:=fun _ hx=>hk₀.trans_le hx.1
  exact ⟨canonical_outer_coefficients_continuousOn.1.mono hs,
    canonical_outer_coefficients_continuousOn.2.mono hs⟩

end RadialPower.ReducedEquations
