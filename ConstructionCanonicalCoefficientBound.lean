import ReducedCanonicalOuterCoefficients

set_option autoImplicit false
noncomputable section
open Set
namespace RadialPower.ReducedEquations
open Matching ProjectionCell ProjectedLinear Geometric

theorem canonical_outer_coefficients_uniform_bound {k₀ k₁ : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) :
    ∃ B : ℝ, 0 < B ∧ ∀ κ ∈ Icc k₀ k₁,
      |canonicalOuterCoefficientU κ|+|canonicalOuterCoefficientV κ| ≤ B := by
  obtain ⟨d,K,_hd,hK,hbound⟩ := radial_jacobian_uniform hk₀ hk
  refine ⟨2*(2*Real.pi*K*Real.exp 1),by positivity,?_⟩
  intro κ hκ
  have hκ0 : 0 < κ := hk₀.trans_le hκ.1
  have hmass : |radialB κ| ≤ K := (hbound κ hκ).2.2.1
  have hU : |Real.exp (1/(1+κ))| ≤ Real.exp 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hV : |Real.exp (κ/(1+κ))| ≤ Real.exp 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hcoef {e : ℝ} (he : |e| ≤ Real.exp 1) : |2*Real.pi*radialB κ*e| ≤ 2*Real.pi*K*Real.exp 1 := by
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hmass (by positivity)) he (abs_nonneg _) (by positivity)
  exact (add_le_add (hcoef hU) (hcoef hV)).trans_eq (by ring)

end RadialPower.ReducedEquations
