import ReducedCanonicalOuterCoefficients

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Set
namespace RadialPower.ReducedEquations
open Matching ProjectedLinear

/-- The literal manuscript coefficients have a uniform compact upper bound
and a strictly positive product bound, both before choosing kappa. -/
theorem canonical_outer_coefficients_uniform_bounds {k₀ k₁:ℝ}
    (hk₀:0 < k₀) (hk:k₀ ≤ k₁) :
    ∃B b:ℝ,0 < B ∧ 0 < b ∧ ∀κ∈Icc k₀ k₁,
      |canonicalOuterCoefficientU κ|+|canonicalOuterCoefficientV κ| ≤ B ∧
      b ≤ canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ := by
  obtain ⟨d,K,_hd,hK,hbound⟩:=radial_jacobian_uniform hk₀ hk
  refine ⟨4*Real.pi*K*Real.exp 1,(4*Real.pi)^2*Real.exp 1,by positivity,by positivity,?_⟩
  intro κ hκ
  have hκ0:=hk₀.trans_le hκ.1
  have hmass:2 ≤ radialB κ := by
    rw [(canonical_masses_closed_form hκ0).2]
    have hh:0 ≤ 1/κ := by positivity
    linarith
  have hmassK:radialB κ ≤ K := (le_abs_self _).trans (hbound κ hκ).2.2.1
  have heU:Real.exp (1/(1+κ)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have heV:Real.exp (κ/(1+κ)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr (by linarith))
  obtain ⟨hU,hV⟩:=canonical_outer_coefficients_pos hκ0
  constructor
  · rw [abs_of_pos hU,abs_of_pos hV]
    unfold canonicalOuterCoefficientU canonicalOuterCoefficientV
    calc
      _ ≤ 2*Real.pi*K*Real.exp 1+2*Real.pi*K*Real.exp 1 := by gcongr
      _ = _ := by ring
  · rw [canonical_outer_coefficients_product hκ0]
    have hm:4*Real.pi ≤ 2*Real.pi*radialB κ := by nlinarith [Real.pi_pos]
    gcongr

end RadialPower.ReducedEquations
