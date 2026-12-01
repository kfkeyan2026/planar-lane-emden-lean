import FiniteExpansionCentralTaylor
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def firstPartial (F : ℝ×ℝ → E) (z : ℝ×ℝ) : E :=
  deriv (fun t => F (t,z.2)) z.1
def secondPartial (F : ℝ×ℝ → E) (z : ℝ×ℝ) : E :=
  deriv (fun t => F (z.1,t)) z.2

theorem firstPartial_eq_fderiv {F : ℝ×ℝ → E} {z : ℝ×ℝ}
    (hf : DifferentiableAt ℝ F z) : firstPartial F z=fderiv ℝ F z (1,0) := by
  exact (hf.hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv

theorem secondPartial_eq_fderiv {F : ℝ×ℝ → E} {z : ℝ×ℝ}
    (hf : DifferentiableAt ℝ F z) : secondPartial F z=fderiv ℝ F z (0,1) := by
  exact (hf.hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv

theorem firstPartial_contDiffAt {F : ℝ×ℝ → E} {z : ℝ×ℝ} (N : ℕ)
    (hf : ContDiffAt ℝ (N+1) F z) : ContDiffAt ℝ N (firstPartial F) z := by
  have he : firstPartial F =ᶠ[𝓝 z] (fun x => fderiv ℝ F x (1,0)) := by
    filter_upwards [hf.eventually (by simp)] with x hx
    exact firstPartial_eq_fderiv (hx.differentiableAt (by simp))
  exact ((hf.fderiv_right (m := N) (by simp)).clm_apply contDiffAt_const).congr_of_eventuallyEq he

theorem secondPartial_contDiffAt {F : ℝ×ℝ → E} {z : ℝ×ℝ} (N : ℕ)
    (hf : ContDiffAt ℝ (N+1) F z) : ContDiffAt ℝ N (secondPartial F) z := by
  have he : secondPartial F =ᶠ[𝓝 z] (fun x => fderiv ℝ F x (0,1)) := by
    filter_upwards [hf.eventually (by simp)] with x hx
    exact secondPartial_eq_fderiv (hx.differentiableAt (by simp))
  exact ((hf.fderiv_right (m := N) (by simp)).clm_apply contDiffAt_const).congr_of_eventuallyEq he

theorem partial_deriv_comm {F : ℝ×ℝ → E} {z : ℝ×ℝ}
    (hf : ContDiffAt ℝ 2 F z) :
    secondPartial (firstPartial F) z=firstPartial (secondPartial F) z := by
  have hd := hf.fderiv_right (m := 1) (by norm_num)
  have hd' := hd.differentiableAt (by norm_num)
  have he1 : firstPartial F =ᶠ[𝓝 z] (fun x => fderiv ℝ F x (1,0)) := by
    filter_upwards [hf.eventually (by simp)] with x hx
    exact firstPartial_eq_fderiv (hx.differentiableAt (by norm_num))
  have he2 : secondPartial F =ᶠ[𝓝 z] (fun x => fderiv ℝ F x (0,1)) := by
    filter_upwards [hf.eventually (by simp)] with x hx
    exact secondPartial_eq_fderiv (hx.differentiableAt (by norm_num))
  rw [secondPartial_eq_fderiv ((firstPartial_contDiffAt 1 hf).differentiableAt (by norm_num)),
    firstPartial_eq_fderiv ((secondPartial_contDiffAt 1 hf).differentiableAt (by norm_num)),
    he1.fderiv_eq,he2.fderiv_eq]
  rw [(hd'.hasFDerivAt.clm_apply (hasFDerivAt_const (1,0) z)).fderiv,
    (hd'.hasFDerivAt.clm_apply (hasFDerivAt_const (0,1) z)).fderiv]
  simpa using (hf.isSymmSndFDerivAt (by norm_num)).eq (0,1) (1,0)

theorem firstPartial_congr_eventually {F G : ℝ×ℝ → E} {z : ℝ×ℝ}
    (he : F =ᶠ[𝓝 z] G) : firstPartial F z=firstPartial G z := by
  have ht : Tendsto (fun t : ℝ => (t,z.2)) (𝓝 z.1) (𝓝 z) :=
    continuousAt_id.prodMk continuousAt_const
  exact (he.comp_tendsto ht).deriv_eq

theorem second_first_first_comm {F : ℝ×ℝ → E} {z : ℝ×ℝ}
    (hf : ContDiffAt ℝ 3 F z) :
    secondPartial (firstPartial (firstPartial F)) z=
      firstPartial (firstPartial (secondPartial F)) z := by
  rw [partial_deriv_comm (firstPartial_contDiffAt 2 hf)]
  apply firstPartial_congr_eventually
  filter_upwards [hf.eventually (by simp)] with x hx
  exact partial_deriv_comm (hx.of_le (by norm_num))

theorem half_second_parameter_coefficient_contDiffAt {F : ℝ×ℝ → E} (N : ℕ)
    (hf : ContDiffAt ℝ (N+2) F 0) :
    ContDiffAt ℝ N (fun τ => (1/2:ℝ) • iteratedDeriv 2 (fun t => F (t,τ)) 0) 0 := by
  have hh := firstPartial_contDiffAt N (firstPartial_contDiffAt (N+1) hf)
  have hc := hh.comp (f := fun τ : ℝ => ((0:ℝ),τ)) 0
    (contDiffAt_const.prodMk contDiffAt_id)
  simpa [firstPartial,iteratedDeriv_succ,iteratedDeriv_zero,Function.comp_def] using hc.const_smul (1/2:ℝ)

/-- A true mixed C3 derivative calculation, identifying the coefficient
of the central derivative with the derivative of the original coefficient. -/
theorem half_second_parameter_coefficient_hasDerivAt {F : ℝ×ℝ → E}
    (hf : ContDiffAt ℝ 3 F 0) :
    HasDerivAt (fun τ => (1/2:ℝ) • iteratedDeriv 2 (fun t => F (t,τ)) 0)
      ((1/2:ℝ) • iteratedDeriv 2 (fun t => deriv (fun τ => F (t,τ)) 0) 0) 0 := by
  have hh := second_first_first_comm hf
  have hc := (half_second_parameter_coefficient_contDiffAt 1 hf).differentiableAt (by norm_num)
  have hd := firstPartial_contDiffAt 1 (firstPartial_contDiffAt 2 hf)
  have hd' : DifferentiableAt ℝ (fun τ : ℝ => firstPartial (firstPartial F) (0,τ)) 0 :=
    (hd.comp (f := fun τ : ℝ => ((0:ℝ),τ)) 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have hsmul := deriv_const_smul (1/2:ℝ) hd'
  have he : deriv (fun τ => (1/2:ℝ) • iteratedDeriv 2 (fun t => F (t,τ)) 0) 0=
      (1/2:ℝ) • iteratedDeriv 2 (fun t => deriv (fun τ => F (t,τ)) 0) 0 := by
    convert! hsmul.trans (congrArg (fun v => (1/2:ℝ) • v) hh) using 1 <;>
      simp only [firstPartial,secondPartial,iteratedDeriv_succ,iteratedDeriv_zero] <;> rfl
  exact he ▸ hc.hasDerivAt

end RadialPower

namespace RadialShooting

def Solution.shiftedRatioCoefficient {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ τ : ℝ) : ComplexProfilePair :=
  (1/2:ℝ) • iteratedDeriv 2 (fun t => sol.ratioSquaredBranch hs κ (t,τ)) 0

theorem Solution.shiftedRatioCoefficient_contDiffAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) (N : ℕ) :
    ContDiffAt ℝ N (sol.shiftedRatioCoefficient hs κ) 0 :=
  RadialPower.half_second_parameter_coefficient_contDiffAt N
    (sol.ratioSquaredBranch_contDiffAt hs (N+2) κ)

theorem Solution.shiftedRatioCoefficient_hasDerivAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    HasDerivAt (sol.shiftedRatioCoefficient hs κ) (sol.ratioCentralCoefficient hs κ) 0 :=
  RadialPower.half_second_parameter_coefficient_hasDerivAt
    (sol.ratioSquaredBranch_contDiffAt hs 3 κ)

end RadialShooting

#print axioms RadialPower.partial_deriv_comm
#print axioms RadialShooting.Solution.shiftedRatioCoefficient_hasDerivAt
