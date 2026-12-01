import FiniteExpansionSourceSecondVariation
import FiniteExpansionMixedCoefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- The literal mixed central/source Taylor coefficient. The formula keeps
all terms produced by differentiating both the exponential and quadratic forcing. -/
theorem parameterPower_central_half_second_deriv {z : ℝ×ℝ → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hz : ContDiffAt ℝ 4 z 0)
    (he : (fun p : ℝ×ℝ => z (-p.1,p.2)) =ᶠ[𝓝 0] z) :
    (1/2:ℝ)*iteratedDeriv 2 (fun t => deriv (fun τ => parameterPower (a*t^2) (z (t,τ))) 0) 0 =
      Real.exp (z 0)*
        ((1/2:ℝ)*iteratedDeriv 2 (fun t => deriv (fun τ => z (t,τ)) 0) 0+
          deriv (fun τ => z (0,τ)) 0*
            ((1/2:ℝ)*iteratedDeriv 2 (fun t => z (t,0)) 0-a*(z 0)^2/2-a*z 0)) := by
  let F : ℝ×ℝ → ℝ := fun p => parameterPower (a*p.1^2) (z p)
  have hF : ContDiffAt ℝ 3 F 0 :=
    parameterPower_contDiffAt_nonnegative_composition 3
      (contDiffAt_const.mul (contDiffAt_fst.pow 2)) (hz.of_le (by norm_num))
      (fun p => mul_nonneg ha (sq_nonneg p.1)) (by norm_num)
  have hcoeff := half_second_parameter_coefficient_hasDerivAt hF
  let b : ℝ → ℝ := fun τ => z (0,τ)
  let k : ℝ → ℝ := fun τ => (1/2:ℝ)*iteratedDeriv 2 (fun t => z (t,τ)) 0
  have hb : ContDiffAt ℝ 1 b 0 := (hz.of_le (by norm_num)).comp
    (f := fun τ : ℝ => ((0:ℝ),τ)) 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hdb : HasDerivAt b (deriv b 0) 0 := (hb.differentiableAt (by norm_num)).hasDerivAt
  have hdk : HasDerivAt k
      ((1/2:ℝ)*iteratedDeriv 2 (fun t => deriv (fun τ => z (t,τ)) 0) 0) 0 := by
    simpa only [k,smul_eq_mul] using
      half_second_parameter_coefficient_hasDerivAt (hz.of_le (by norm_num))
  have ht : Tendsto (fun τ : ℝ => ((0:ℝ),τ)) (𝓝 0) (𝓝 0) :=
    continuousAt_const.prodMk continuousAt_id
  have heq : (fun τ => (1/2:ℝ) • iteratedDeriv 2 (fun t => F (t,τ)) 0) =ᶠ[𝓝 0]
      (fun τ => Real.exp (b τ)*(k τ-a*(b τ)^2/2)) := by
    filter_upwards [ht.eventually (hz.eventually (by simp)),
      ht.eventually (eventually_eventually_nhds.mpr he)] with τ hτ heτ
    have hline : Tendsto (fun t : ℝ => (t,τ)) (𝓝 0) (𝓝 (0,τ)) :=
      continuousAt_id.prodMk continuousAt_const
    have hc : ContDiffAt ℝ 4 (fun t => z (t,τ)) 0 := hτ.comp
      (f := fun t : ℝ => (t,τ)) 0 (contDiffAt_id.prodMk contDiffAt_const)
    have hle : (fun t => z (-t,τ)) =ᶠ[𝓝 0] (fun t => z (t,τ)) := hline.eventually heτ
    simpa only [F,b,k,smul_eq_mul] using
      parameterPower_even_curve_half_second_deriv ha hc hle
  have hD := (hdb.exp.mul (hdk.sub (((hdb.pow 2).const_mul a).div_const 2))).deriv
  have hh := hcoeff.deriv.symm.trans (heq.deriv_eq.trans hD)
  simp only [F,b,k,Pi.sub_apply,Pi.pow_apply,smul_eq_mul] at hh
  have hzero : ((0:ℝ),(0:ℝ))=(0:ℝ×ℝ) := rfl
  rw [hzero] at hh
  rw [hh]
  norm_num
  ring

end RadialPower

#print axioms RadialPower.parameterPower_central_half_second_deriv
