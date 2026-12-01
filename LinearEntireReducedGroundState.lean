import LinearEntireModeReduction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower.LinearInverse

def reducedTranslationU {s : ℝ} (sol : Solution s) : ℝ → ℝ :=
  -massAverage (fun r => -Real.exp (sol.v r))
def reducedTranslationV {s : ℝ} (sol : Solution s) : ℝ → ℝ :=
  -massAverage (fun r => -Real.exp (sol.u r))
def reducedTranslationDU {s : ℝ} (sol : Solution s) : ℝ → ℝ :=
  -massAverageSlope (fun r => -Real.exp (sol.v r))
def reducedTranslationDV {s : ℝ} (sol : Solution s) : ℝ → ℝ :=
  -massAverageSlope (fun r => -Real.exp (sol.u r))

theorem reduced_translation_values {s : ℝ} (sol : Solution s) :
    reducedTranslationU sol 0 = 1/2 ∧ reducedTranslationV sol 0 = Real.exp s/2 ∧
    ∀ r > 0, reducedTranslationU sol r = entireTranslationU sol r/r ∧
      reducedTranslationV sol r = entireTranslationV sol r/r := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [reducedTranslationU, massAverage_zero, sol.initial_v]
  · simp only [reducedTranslationV, Pi.neg_apply, massAverage_zero, sol.initial_u,
      neg_div, neg_neg]
  intro r hr
  constructor
  · dsimp [reducedTranslationU, entireTranslationU]
    rw [massAverage_pos hr, ← sol.equation_u.flux hr.le]
    field_simp
  · dsimp [reducedTranslationV, entireTranslationV]
    rw [massAverage_pos hr, ← sol.equation_v.flux hr.le]
    field_simp

private theorem four_equation_of_quotient {F dF phi f : ℝ → ℝ}
    (hF : ContinuousOn F (Ici 0)) (hdF : ContinuousOn dF (Ici 0))
    (hf : ContinuousOn f (Ici 0))
    (hd : ∀ r ≥ 0, HasDerivAt F (dF r) r)
    (he : ∀ r > 0, F r = phi r / r)
    (hq : ∀ r > 0, HasDerivAt (deriv (fun t => phi t/t))
      (f r - 3 * deriv (fun t => phi t/t) r / r) r) :
    FourRadialEquation F dF f where
  continuous := hF
  continuous_slope := hdF
  continuous_source := hf
  derivative := hd
  equation := by
    intro r hr
    have hnear : F =ᶠ[𝓝 r] (fun t => phi t/t) := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      exact he t ht
    have hsl : dF =ᶠ[𝓝 r] deriv F := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      exact (hd t ht.le).deriv.symm
    have hdq := hsl.trans hnear.deriv
    convert! (hq r hr).congr_of_eventuallyEq hdq using 1
    rw [hdq.eq_of_nhds]

/-- The frequency-one positive ground state divided by r has a genuine
regular four-dimensional equation across the centre, constructed from the
actual source averages. No centre extension or reduced ODE is assumed. -/
theorem reduced_translation_four_equations {s : ℝ} (sol : Solution s) :
    FourRadialEquation (reducedTranslationU sol) (reducedTranslationDU sol)
      (fun r => -Real.exp (sol.v r) * reducedTranslationV sol r) ∧
    FourRadialEquation (reducedTranslationV sol) (reducedTranslationDV sol)
      (fun r => -Real.exp (sol.u r) * reducedTranslationU sol r) := by
  have hU := (massAverage_continuousOn sol.equation_u.continuous_source
    sol.planar_source_remainders.1).neg
  have hV := (massAverage_continuousOn sol.equation_v.continuous_source
    sol.planar_source_remainders.2).neg
  have hdU := (massAverageSlope_continuousOn sol.equation_u.continuous_source
    sol.planar_source_remainders.1).neg
  have hdV := (massAverageSlope_continuousOn sol.equation_v.continuous_source
    sol.planar_source_remainders.2).neg
  have hmode : EntireAngularMode sol 1 (entireTranslationU sol) (entireTranslationV sol) :=
    ⟨fun r hr => (entire_translation_contDiffAt sol 2 hr).1,
      fun r hr => (entire_translation_contDiffAt sol 2 hr).2,
      fun r hr => by simpa only [one_mul] using (entire_translation_mode_one sol hr).2.2.1.deriv,
      fun r hr => by simpa only [one_mul] using (entire_translation_mode_one sol hr).2.2.2.deriv⟩
  have he := (reduced_translation_values sol).2.2
  constructor
  · apply four_equation_of_quotient hU hdU
      ((Real.continuous_exp.comp_continuousOn sol.equation_v.continuous).neg.mul hV)
      (fun r hr => (massAverage_hasDerivAt sol.equation_u.continuous_source
        sol.planar_source_remainders.1 hr).neg) (fun r hr => (he r hr).1)
    intro r hr
    change HasDerivAt (deriv (fun t => entireTranslationU sol t / t))
      (-Real.exp (sol.v r) * reducedTranslationV sol r -
        3 * deriv (fun t => entireTranslationU sol t / t) r / r) r
    rw [(he r hr).2]
    exact (first_angular_mode_reduced_equations sol hmode hr).1
  · apply four_equation_of_quotient hV hdV
      ((Real.continuous_exp.comp_continuousOn sol.equation_u.continuous).neg.mul hU)
      (fun r hr => (massAverage_hasDerivAt sol.equation_v.continuous_source
        sol.planar_source_remainders.2 hr).neg) (fun r hr => (he r hr).2)
    intro r hr
    change HasDerivAt (deriv (fun t => entireTranslationV sol t / t))
      (-Real.exp (sol.u r) * reducedTranslationU sol r -
        3 * deriv (fun t => entireTranslationV sol t / t) r / r) r
    rw [(he r hr).1]
    exact (first_angular_mode_reduced_equations sol hmode hr).2

end RadialPower.LinearInverse
