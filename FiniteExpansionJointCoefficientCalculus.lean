import FiniteExpansionMomentUniformIdentification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def parameterTimePartial (F : ℝ×P → E) (z : ℝ×P) : E :=
  deriv (fun t => F (t,z.2)) z.1

theorem parameterTimePartial_eq_fderiv {F : ℝ×P → E} {z : ℝ×P}
    (hf : DifferentiableAt ℝ F z) :
    parameterTimePartial F z=fderiv ℝ F z (1,0) :=
  (hf.hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv

theorem parameterTimePartial_contDiffAt {F : ℝ×P → E} {z : ℝ×P} (N : ℕ)
    (hf : ContDiffAt ℝ (N+1) F z) : ContDiffAt ℝ N (parameterTimePartial F) z := by
  have he : parameterTimePartial F =ᶠ[𝓝 z] (fun x => fderiv ℝ F x (1,0)) := by
    filter_upwards [hf.eventually (by simp)] with x hx
    exact parameterTimePartial_eq_fderiv (hx.differentiableAt (by simp))
  exact ((hf.fderiv_right (m := N) (by simp)).clm_apply contDiffAt_const).congr_of_eventuallyEq he

theorem half_second_aux_parameter_contDiffAt {F : ℝ×P → E} (N : ℕ)
    (hf : ContDiffAt ℝ (N+2) F 0) :
    ContDiffAt ℝ N (fun p => (1/2:ℝ) • iteratedDeriv 2 (fun t => F (t,p)) 0) 0 := by
  have hh := parameterTimePartial_contDiffAt N (parameterTimePartial_contDiffAt (N+1) hf)
  have hc := hh.comp (f := fun p : P => ((0:ℝ),p)) 0
    (contDiffAt_const.prodMk contDiffAt_id)
  simpa [parameterTimePartial,iteratedDeriv_succ,iteratedDeriv_zero,Function.comp_def]
    using hc.const_smul (1/2:ℝ)

theorem half_second_parameter_coefficient_hasDerivAt_point {F : ℝ×ℝ → E} {τ : ℝ}
    (hf : ContDiffAt ℝ 3 F (0,τ)) :
    HasDerivAt (fun σ => (1/2:ℝ) • iteratedDeriv 2 (fun t => F (t,σ)) 0)
      ((1/2:ℝ) • iteratedDeriv 2 (fun t => deriv (fun σ => F (t,σ)) τ) 0) τ := by
  let G : ℝ×ℝ → E := fun z => F (z.1,τ+z.2)
  have hc : ContDiffAt ℝ 3 G 0 := by
    have hh : ContDiffAt ℝ 3 F (((0:ℝ),τ+0)) := by simpa only [add_zero] using hf
    exact hh.comp 0 (contDiffAt_fst.prodMk (contDiffAt_const.add contDiffAt_snd))
  have hh := half_second_parameter_coefficient_hasDerivAt hc
  have he : (fun t => deriv (fun σ => G (t,σ)) 0)=
      (fun t => deriv (fun σ => F (t,σ)) τ) := by
    funext t
    simpa only [G,add_zero] using deriv_comp_const_add (fun σ => F (t,σ)) τ 0
  rw [he] at hh
  have hshift : HasDerivAt (fun σ => (1/2:ℝ) • iteratedDeriv 2 (fun t => F (t,τ+σ)) 0)
      ((1/2:ℝ) • iteratedDeriv 2 (fun t => deriv (fun σ => F (t,σ)) τ) 0) (τ-τ) := by
    simpa only [G,sub_self] using hh
  convert! hshift.comp_sub_const τ τ using 1
  simp

end RadialPower

#print axioms RadialPower.half_second_aux_parameter_contDiffAt
#print axioms RadialPower.half_second_parameter_coefficient_hasDerivAt_point
