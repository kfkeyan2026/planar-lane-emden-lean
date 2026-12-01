import FiniteExpansionCentralSourceFormula
import FiniteExpansionCoefficientEquation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem central_derivative_const_add_linear {y : ℝ×ℝ → E}
    (hy : ContDiffAt ℝ 1 y 0) (b : ℝ) (A : E →L[ℝ] ℝ) :
    (fun t => deriv (fun τ => b+A (y (t,τ))) 0) =ᶠ[𝓝 0]
      (fun t => A (deriv (fun τ => y (t,τ)) 0)) := by
  have ht : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [ht.eventually (hy.eventually (by simp))] with t hyt
  have hd : DifferentiableAt ℝ (fun τ => y (t,τ)) 0 :=
    (hyt.comp (f := fun τ : ℝ => (t,τ)) 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  exact ((A.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).const_add b).deriv

theorem parameterPower_central_linear_half_second_deriv {y : ℝ×ℝ → E} {a : ℝ}
    (ha : 0 ≤ a) (hy : ContDiffAt ℝ 4 y 0) (hy0 : y 0=0)
    (he : (fun p : ℝ×ℝ => y (-p.1,p.2)) =ᶠ[𝓝 0] y)
    (b : ℝ) (A : E →L[ℝ] ℝ) :
    (1/2:ℝ)*iteratedDeriv 2
      (fun t => deriv (fun τ => parameterPower (a*t^2) (b+A (y (t,τ)))) 0) 0 =
      Real.exp b*(A ((1/2:ℝ) • iteratedDeriv 2
        (fun t => deriv (fun τ => y (t,τ)) 0) 0)+
        A (deriv (fun τ => y (0,τ)) 0)*
          (A ((1/2:ℝ) • iteratedDeriv 2 (fun t => y (t,0)) 0)-a*b^2/2-a*b)) := by
  let z : ℝ×ℝ → ℝ := fun p => b+A (y p)
  have hz : ContDiffAt ℝ 4 z 0 := contDiffAt_const.add (A.contDiff.contDiffAt.comp 0 hy)
  have hez : (fun p : ℝ×ℝ => z (-p.1,p.2)) =ᶠ[𝓝 0] z :=
    he.fun_comp (fun v => b+A v)
  have hh := parameterPower_central_half_second_deriv ha hz hez
  have hv : ContDiffAt ℝ 2 (fun t => y (t,0)) 0 := (hy.of_le (by norm_num)).comp
    (f := fun t : ℝ => (t,(0:ℝ))) 0 (contDiffAt_id.prodMk contDiffAt_const)
  have hc : ContDiffAt ℝ 2 (fun t => deriv (fun τ => y (t,τ)) 0) 0 :=
    central_derivative_contDiffAt 2 (hy.of_le (by norm_num))
  have hcentral := central_derivative_const_add_linear (hy.of_le (by norm_num)) b A
  have hcentral0 := hcentral.eq_of_nhds
  have hcentral2 := hcentral.iteratedDeriv_eq 2
  rw [iteratedDeriv_linear_local A 2 hc] at hcentral2
  have hvalue : iteratedDeriv 2 (fun t => b+A (y (t,0))) 0=
      A (iteratedDeriv 2 (fun t => y (t,0)) 0) := by
    rw [iteratedDeriv_const_add (by norm_num : 0 < (2:ℕ)),iteratedDeriv_linear_local A 2 hv]
  dsimp only [z] at hh
  rw [hy0,map_zero,add_zero,hcentral2,hcentral0,hvalue] at hh
  simpa only [map_smul,smul_eq_mul] using hh

end RadialPower

#print axioms RadialPower.central_derivative_const_add_linear
#print axioms RadialPower.parameterPower_central_linear_half_second_deriv
