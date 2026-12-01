import FiniteExpansionCentralLinearSource
import FiniteExpansionBranchSourceVariation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialPower
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem parameterPower_central_linear_half_second_deriv_general
    {y : ℝ×ℝ → E} {a : ℝ} (ha : 0 ≤ a) (hy : ContDiffAt ℝ 4 y 0)
    (he : (fun p : ℝ×ℝ => y (-p.1,p.2)) =ᶠ[𝓝 0] y)
    (b : ℝ) (A : E →L[ℝ] ℝ) :
    (1/2:ℝ)*iteratedDeriv 2
      (fun t => deriv (fun τ => parameterPower (a*t^2) (b+A (y (t,τ)))) 0) 0 =
      Real.exp (b+A (y 0))*(A ((1/2:ℝ) • iteratedDeriv 2
        (fun t => deriv (fun τ => y (t,τ)) 0) 0)+
        A (deriv (fun τ => y (0,τ)) 0)*
          (A ((1/2:ℝ) • iteratedDeriv 2 (fun t => y (t,0)) 0)-
            a*(b+A (y 0))^2/2-a*(b+A (y 0)))) := by
  let z : ℝ×ℝ → ℝ := fun p => b+A (y p)
  have hz : ContDiffAt ℝ 4 z 0 :=
    contDiffAt_const.add (A.contDiff.contDiffAt.comp 0 hy)
  have hez : (fun p : ℝ×ℝ => z (-p.1,p.2)) =ᶠ[𝓝 0] z :=
    he.fun_comp (fun v => b+A v)
  have hh := parameterPower_central_half_second_deriv ha hz hez
  have hv : ContDiffAt ℝ 2 (fun t => y (t,0)) 0 :=
    (hy.of_le (by norm_num)).comp
      (f := fun t : ℝ => (t,(0:ℝ))) 0
      (contDiffAt_id.prodMk contDiffAt_const)
  have hc : ContDiffAt ℝ 2 (fun t => deriv (fun τ => y (t,τ)) 0) 0 :=
    central_derivative_contDiffAt 2 (hy.of_le (by norm_num))
  have hcentral :=
    central_derivative_const_add_linear (hy.of_le (by norm_num)) b A
  have hcentral0 := hcentral.eq_of_nhds
  have hcentral2 := hcentral.iteratedDeriv_eq 2
  rw [iteratedDeriv_linear_local A 2 hc] at hcentral2
  have hvalue : iteratedDeriv 2 (fun t => b+A (y (t,0))) 0 =
      A (iteratedDeriv 2 (fun t => y (t,0)) 0) := by
    rw [iteratedDeriv_const_add (by norm_num : 0 < (2:ℕ)),
      iteratedDeriv_linear_local A 2 hv]
  dsimp only [z] at hh
  rw [hcentral2,hcentral0,hvalue] at hh
  simpa only [map_smul,smul_eq_mul] using hh

end RadialPower

namespace RadialShooting.ComplexPotentialData

theorem central_coefficient_linear_profile_continuousOn (d : ComplexPotentialData)
    {y : ℝ×ℝ → LogProfileSpace} {a : ℝ} (ha : 0 ≤ a)
    (hy : ContDiffAt ℝ 4 y 0)
    (he : (fun p : ℝ×ℝ => y (-p.1,p.2)) =ᶠ[𝓝 0] y) :
    ContinuousOn (fun r => (1/2:ℝ)*iteratedDeriv 2
      (fun t => deriv (fun τ => RadialPower.parameterPower (a*t^2)
        (d.base r+weightedProfileReal d (y (t,τ)) r)) 0) 0) (Ici 0) := by
  have heq :
      (fun r => (1/2:ℝ)*iteratedDeriv 2
        (fun t => deriv (fun τ => RadialPower.parameterPower (a*t^2)
          (d.base r+weightedProfileReal d (y (t,τ)) r)) 0) 0) =
      (fun r => Real.exp (d.base r+weightedProfileReal d (y 0) r) *
        (weightedProfileReal d
            ((1/2:ℝ) • iteratedDeriv 2
              (fun t => deriv (fun τ => y (t,τ)) 0) 0) r +
          weightedProfileReal d (deriv (fun τ => y (0,τ)) 0) r *
            (weightedProfileReal d
                ((1/2:ℝ) • iteratedDeriv 2 (fun t => y (t,0)) 0) r -
              a*(d.base r+weightedProfileReal d (y 0) r)^2/2 -
              a*(d.base r+weightedProfileReal d (y 0) r)))) := by
    funext r
    simpa only [weightedRealEvaluation_apply] using
      RadialPower.parameterPower_central_linear_half_second_deriv_general
        ha hy he (d.base r) (d.weightedRealEvaluation r)
  rw [heq]
  have hb : ContinuousOn
      (fun r => d.base r+weightedProfileReal d (y 0) r) (Ici 0) :=
    d.base_continuous.add (weightedProfileReal_continuous d (y 0))
  have hm := weightedProfileReal_continuous d
    ((1/2:ℝ) • iteratedDeriv 2
      (fun t => deriv (fun τ => y (t,τ)) 0) 0)
  have hd := weightedProfileReal_continuous d
    (deriv (fun τ => y (0,τ)) 0)
  have hv := weightedProfileReal_continuous d
    ((1/2:ℝ) • iteratedDeriv 2 (fun t => y (t,0)) 0)
  have hquad : ContinuousOn
      (fun r => a*(d.base r+weightedProfileReal d (y 0) r)^2/2)
      (Ici 0) :=
    (continuousOn_const.mul (hb.pow 2)).div continuousOn_const
      (by intro r hr; norm_num)
  exact (Real.continuous_exp.comp_continuousOn hb).mul
    (hm.add (hd.mul
      ((hv.sub hquad).sub (continuousOn_const.mul hb))))

end RadialShooting.ComplexPotentialData

#print axioms RadialPower.parameterPower_central_linear_half_second_deriv_general
#print axioms RadialShooting.ComplexPotentialData.central_coefficient_linear_profile_continuousOn
