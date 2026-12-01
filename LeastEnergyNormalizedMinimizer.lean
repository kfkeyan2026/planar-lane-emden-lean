import GreenQuotientInfimum
import LeastEnergyCompactNormAttainment

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PlanarPDE.LeastEnergy
open PlanarPDE.GreenQuotient

/-- An attained operator norm gives a genuinely normalized minimizer of
the original quotient over the entire source space. -/
theorem normalized_quotient_minimizer_of_norm_attainment
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) (hi : Function.Injective T) (hT : T ≠ 0)
    {x : X} (hx : ‖x‖ = 1) (hTx : ‖T x‖ = ‖T‖) :
    ∃ f : X, ‖T f‖ = 1 ∧ ‖f‖ = normQuotientInf T ∧
      0 < normQuotientInf T := by
  have hTn : 0 < ‖T‖ := norm_pos_iff.mpr hT
  have hx0 : x ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at hx
    exact zero_ne_one hx
  have hS : normQuotientInf T = 1/‖T‖ := by
    apply le_antisymm
    · simpa only [hx,hTx] using normQuotientInf_le_trial T hx0
    · exact normQuotientInf_lower T hi hTn (fun y => T.le_opNorm y) hx0
  refine ⟨‖T‖⁻¹ • x,?_,?_,?_⟩
  · rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hTn),hTx]
    exact inv_mul_cancel₀ hTn.ne'
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hTn),hx,mul_one,hS]
    exact (one_div _).symm
  · rw [hS]
    positivity

end PlanarPDE.LeastEnergy
