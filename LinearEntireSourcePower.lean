import LinearEntireTranslationEnds
import RadialUniformLogTail
import RadialEntireMassTail
import RadialPositiveFlux

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse

/-- A genuine finite-mass entire solution has a superquadratic source tail.
Both the exponent margin and the constant are obtained from actual fluxes. -/
theorem entire_source_superquadratic_decay {s : ℝ} (sol : Solution s)
    (hfin : FiniteMass sol) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ r ≥ 1,
      Real.exp (sol.u r) + Real.exp (sol.v r) ≤ C*r^(-2-d) := by
  obtain ⟨R,hR,hfu,hfv⟩ := sol.finite_mass_iff_fluxes.mp hfin
  let T := max 1 R
  have hT : 1 ≤ T := le_max_left _ _
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hmu := sol.negative_equation_u.flux_monotone
    (fun r _ => (Real.exp_pos _).le) hR.le hT0 (le_max_right 1 R)
  have hmv := sol.negative_equation_v.flux_monotone
    (fun r _ => (Real.exp_pos _).le) hR.le hT0 (le_max_right 1 R)
  rw [←sol.negative_equation_u.flux hR.le] at hfu
  rw [←sol.negative_equation_v.flux hR.le] at hfv
  have hTu : 2 < -T*sol.du T := by nlinarith
  have hTv : 2 < -T*sol.dv T := by nlinarith
  let d := (min (-T*sol.du T) (-T*sol.dv T)-2)/2
  have hd : 0 < d := by dsimp [d]; linarith [lt_min hTu hTv]
  have hdu : 2+d ≤ -T*sol.du T := by
    dsimp [d]; linarith [min_le_left (-T*sol.du T) (-T*sol.dv T)]
  have hdv : 2+d ≤ -T*sol.dv T := by
    dsimp [d]; linarith [min_le_right (-T*sol.du T) (-T*sol.dv T)]
  let B := |s|+(2+d)*Real.log T
  refine ⟨d,2*Real.exp B,hd,mul_pos (by norm_num) (Real.exp_pos _),?_⟩
  intro r hr
  have hu := sol.equation_u.log_upper_of_negative_flux
    (fun t _ => neg_nonpos.mpr (Real.exp_pos _).le)
    (fun t ht => (sol.decrease_and_tendsto.2.2.1 t ht).1.trans (le_abs_self s))
    (by linarith : 0 ≤ 2+d) hT hdu hr
  have hv := sol.equation_v.log_upper_of_negative_flux
    (fun t _ => neg_nonpos.mpr (Real.exp_pos _).le)
    (fun t ht => (sol.decrease_and_tendsto.2.2.1 t ht).2.trans (abs_nonneg s))
    (by linarith : 0 ≤ 2+d) hT hdv hr
  have he : Real.exp (B-(2+d)*Real.log r)=Real.exp B*r^(-2-d) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hr),←Real.exp_add]
    congr 1; ring
  have heu := Real.exp_le_exp.mpr hu
  have hev := Real.exp_le_exp.mpr hv
  change Real.exp (sol.u r) ≤ Real.exp (B-(2+d)*Real.log r) at heu
  change Real.exp (sol.v r) ≤ Real.exp (B-(2+d)*Real.log r) at hev
  rw [he] at heu hev
  nlinarith

end RadialPower.LinearInverse
