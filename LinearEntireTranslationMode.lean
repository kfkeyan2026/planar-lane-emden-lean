import RadialDilationKernel
import ProjectionActualRadialODE

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower.LinearInverse

/-- Differentiating the actual radial equation produces the angular mode one
equation; the differentiated function is the original, identified slope. -/
theorem regularEquation_slope_angular_equation {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) {r df : ℝ} (hr : 0 < r)
    (hf : HasDerivAt f df r) :
    HasDerivAt (deriv dw) (df - deriv dw r / r + dw r / r ^ 2) r := by
  have he : deriv dw =ᶠ[𝓝 r] (fun t => f t - dw t / t) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (h.equation t ht).deriv
  have hh := hf.sub ((h.equation r hr).div (hasDerivAt_id r) hr.ne')
  have hd := hh.congr_of_eventuallyEq he
  convert! hd using 1
  rw [(h.equation r hr).deriv]
  simp only [id_eq]
  field_simp
  ring

def entireTranslationU {s : ℝ} (sol : Solution s) (r : ℝ) : ℝ := -sol.du r
def entireTranslationV {s : ℝ} (sol : Solution s) (r : ℝ) : ℝ := -sol.dv r

theorem entire_translation_actual_positive {s : ℝ} (sol : Solution s)
    {r : ℝ} (hr : 0 < r) :
    entireTranslationU sol r = -deriv sol.u r ∧
    entireTranslationV sol r = -deriv sol.v r ∧
    0 < entireTranslationU sol r ∧ 0 < entireTranslationV sol r := by
  exact ⟨congrArg Neg.neg (sol.equation_u.slope_eq_deriv hr.le),
    congrArg Neg.neg (sol.equation_v.slope_eq_deriv hr.le),
    sol.negative_equation_u.slope_pos hr (fun t _ => Real.exp_pos (sol.v t)),
    sol.negative_equation_v.slope_pos hr (fun t _ => Real.exp_pos (sol.u t))⟩

/-- These are genuine ordinary second derivatives on the punctured half-line,
with the positive translation ground state constructed from the entire IVP. -/
theorem entire_translation_mode_one {s : ℝ} (sol : Solution s)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (entireTranslationU sol)
      (Real.exp (sol.v r) - entireTranslationU sol r / r) r ∧
    HasDerivAt (entireTranslationV sol)
      (Real.exp (sol.u r) - entireTranslationV sol r / r) r ∧
    HasDerivAt (deriv (entireTranslationU sol))
      (-Real.exp (sol.v r) * entireTranslationV sol r -
        deriv (entireTranslationU sol) r / r + entireTranslationU sol r / r ^ 2) r ∧
    HasDerivAt (deriv (entireTranslationV sol))
      (-Real.exp (sol.u r) * entireTranslationU sol r -
        deriv (entireTranslationV sol) r / r + entireTranslationV sol r / r ^ 2) r := by
  have hu := (sol.equation_u.equation r hr).neg
  have hv := (sol.equation_v.equation r hr).neg
  have heu : deriv (entireTranslationU sol) = fun t => -deriv sol.du t := by
    funext t
    exact deriv.neg
  have hev : deriv (entireTranslationV sol) = fun t => -deriv sol.dv t := by
    funext t
    exact deriv.neg
  have hsu := ((sol.equation_v.derivative r hr.le).exp).neg
  have hsv := ((sol.equation_u.derivative r hr.le).exp).neg
  have hdu := (regularEquation_slope_angular_equation sol.equation_u hr hsu).neg
  have hdv := (regularEquation_slope_angular_equation sol.equation_v hr hsv).neg
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert! hu using 1
    dsimp [entireTranslationU]
    ring
  · convert! hv using 1
    dsimp [entireTranslationV]
    ring
  · rw [heu]
    convert! hdu using 1
    dsimp [entireTranslationU, entireTranslationV]
    ring
  · rw [hev]
    convert! hdv using 1
    dsimp [entireTranslationU, entireTranslationV]
    ring

/-- The precise positive tail constants come from the actual finite masses. -/
theorem entire_translation_mass_limits {s : ℝ} (sol : Solution s)
    (hfin : FiniteMass sol) :
    Tendsto (fun r => r * entireTranslationU sol r) atTop
      (𝓝 (∫ r in Ioi 0, r * Real.exp (sol.v r))) ∧
    Tendsto (fun r => r * entireTranslationV sol r) atTop
      (𝓝 (∫ r in Ioi 0, r * Real.exp (sol.u r))) ∧
    2 < (∫ r in Ioi 0, r * Real.exp (sol.v r)) ∧
    2 < (∫ r in Ioi 0, r * Real.exp (sol.u r)) := by
  have hm := sol.finite_mass_identity hfin.1 hfin.2
  refine ⟨?_, ?_, hm.1, hm.2.1⟩
  · apply (intervalIntegral_tendsto_integral_Ioi 0 hfin.2 tendsto_id).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact (sol.negative_equation_u.flux hr).symm
  · apply (intervalIntegral_tendsto_integral_Ioi 0 hfin.1 tendsto_id).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact (sol.negative_equation_v.flux hr).symm

end RadialPower.LinearInverse
