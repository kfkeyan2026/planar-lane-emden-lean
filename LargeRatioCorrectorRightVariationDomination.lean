import LargeRatioCorrectorRightVariationGrowth
import LargeRatioCorrectorVariationContinuity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

/-- One actual integrable envelope controls the source derivative along
the small-ratio branch up to its endpoint. The scalar symmetric profile supplies
the weighted integrability; no endpoint mass derivative is assumed. -/
theorem prescribed_small_ratio_variation_density_dominated :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioi 0) ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ r > 0,
        ‖r*Real.exp ((globalSolution (massRatioParameter globalSolution κ )).v r)*
          (actualLinearizedSolution globalSolution (massRatioParameter globalSolution κ)).Q r‖
          ≤ bound r := by
  obtain ⟨A,hA,hgrowth⟩ := prescribed_small_ratio_variation_uniform_growth
  have hS := (finite_mass_parameters_interval globalSolution).1
  obtain ⟨M,hM,hc⟩ := actual_variation_compact_first_jet_bound hS.le
    (by norm_num : (0:ℝ) ≤ 1)
  have hcompact (κ:ℝ) (hκ:0<κ) (r:ℝ) (hr:r∈Icc 0 1) :
      let L := actualLinearizedSolution globalSolution (massRatioParameter globalSolution κ)
      |L.Q r|+|L.P r|+r*(|L.dQ r|+|L.dP r|) ≤ M := by
    have hs := (massRatioParameter_spec globalSolution hκ).1
    rw [(finite_mass_parameters_interval globalSolution).2] at hs
    have hh := hc _ (abs_lt.mpr hs).le _ (actualLinearizedSolution globalSolution _) r hr
    simpa only [add_comm] using hh
  let d := equalSolution.complexPotentialDataV equalSolution_finite_mass
  let C := A+M
  let B := fun r : ℝ => C*(radialSourceWeight r*(globalLogWeight d.B r)^4*
    Real.exp (equalProfile r))
  have hC : 0 < C := by dsimp [C]; positivity
  have hi : IntegrableOn B (Ioi 0) := by
    have he : d.base=equalProfile := rfl
    dsimp only [B]
    rw [←he]
    exact (d.base_moment_integrable 4).const_mul C
  refine ⟨B,hi,?_⟩
  intro κ hκ hκ1 r hr
  let L := actualLinearizedSolution globalSolution (massRatioParameter globalSolution κ)
  let W := globalLogWeight d.B r
  have hW : 1 ≤ W := (radialLogWeight_ge_one hr.le).trans
    (globalLogWeight_comparable d.B_nonneg d.B_integrable hr.le).1
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hW4 : 1 ≤ W^4 := one_le_pow₀ hW
  have hP : |L.Q r| ≤ C*W^4 := by
    by_cases hr1 : 1 ≤ r
    · have hh := (hgrowth κ hκ hκ1 r hr1).1
      have hlog : 1+Real.log r ≤ W := by
        have hmon := Real.log_le_log hr (show r ≤ 2+r by linarith)
        have hw := (globalLogWeight_comparable d.B_nonneg d.B_integrable hr.le).1
        dsimp only [radialLogWeight] at hw
        have hh : 1+Real.log r ≤ 1+Real.log (2+r) := by linarith
        exact hh.trans hw
      have hp : (1+Real.log r)^4 ≤ W^4 := by
        exact pow_le_pow_left₀ (by linarith [Real.log_nonneg hr1]) hlog _
      exact hh.trans (mul_le_mul (show A ≤ C by dsimp [C];linarith) hp
        (by positivity) hC.le)
    · have hh := hcompact κ hκ r ⟨hr.le,(le_of_not_ge hr1)⟩
      change |L.Q r|+|L.P r|+r*(|L.dQ r|+|L.dP r|) ≤ M at hh
      have hp : |L.Q r| ≤ M := by
        nlinarith [abs_nonneg (L.P r),mul_nonneg hr.le
          (add_nonneg (abs_nonneg (L.dQ r)) (abs_nonneg (L.dP r)))]
      exact hp.trans ((show M ≤ C by dsimp [C];linarith).trans
        (le_mul_of_one_le_right hC.le hW4))
  have he := Real.exp_le_exp.mpr (prescribed_small_ratio_profile_order hκ hκ1 hr.le).2
  rw [norm_mul,norm_mul,Real.norm_eq_abs,abs_of_pos hr,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),Real.norm_eq_abs]
  have hh := mul_le_mul (mul_le_mul (radialSourceWeight_ge_self (t:=r)) he
    (Real.exp_pos _).le (radialSourceWeight_nonneg hr.le)) hP
    (abs_nonneg _) (mul_nonneg (radialSourceWeight_nonneg hr.le) (Real.exp_pos _).le)
  change _ ≤ B r
  exact hh.trans_eq (by dsimp [B,W]; ring)

end RadialShooting.LargeRatioCorrector
