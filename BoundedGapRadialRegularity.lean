import MatchingLeadingConstants
import BoundedGapLeadingRates

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set RadialShooting
open scoped Topology ContDiff
namespace RadialPower.BoundedGap
open Matching

/-- The actual mass-ratio coordinate at the symmetric ratio is zero.
This follows from the genuine interchange symmetry and coordinate uniqueness. -/
theorem actual_shape_at_one : massRatioParameter globalSolution 1=0 := by
  have hs:=zero_mem_finite_mass_parameters globalSolution
  have hm:=shooting_masses_identity globalSolution hs
  have he:shootingMassA globalSolution 0=shootingMassB globalSolution 0:=by
    unfold shootingMassA shootingMassB
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hh:=solution_unique (globalSolution 0) equalSolution r hr.le
    exact congrArg (fun y:ℝ=>r*Real.exp y) (hh.2.trans hh.1.symm)
  have hr:shootingMassRatio globalSolution 0=1:=by
    rw [shootingMassRatio,he]
    exact div_self (ne_of_gt (by linarith [hm.2.1]))
  exact (massRatioParameter_unique globalSolution (by norm_num : (0:ℝ)<1) hs hr).symm

/-- A common true Lipschitz bound for the entire-profile coordinate and the
actual matching constant on a fixed neighborhood of the scalar ratio. -/
theorem actual_radial_data_lipschitz_near_one :
    ∃C:ℝ,0<C ∧ ∀κ∈Icc (1/2:ℝ) (3/2),∀κ'∈Icc (1/2:ℝ) (3/2),
      |massRatioParameter globalSolution κ-massRatioParameter globalSolution κ'|+
      |radialLambda κ-radialLambda κ'| ≤ C*|κ-κ'| := by
  have hs:ContDiffOn ℝ 1 (massRatioParameter globalSolution) (Icc (1/2:ℝ) (3/2)):=by
    intro κ hκ
    exact ((massRatioParameter_contDiffAt globalSolution (by linarith [hκ.1])).of_le
      (by norm_num)).contDiffWithinAt
  have hl:ContDiffOn ℝ 1 radialLambda (Icc (1/2:ℝ) (3/2)):=by
    intro κ hκ
    exact ((actual_leading_constants_smooth (by linarith [hκ.1]) 1).2.2.1).contDiffWithinAt
  obtain ⟨Ls,hLs⟩:=hs.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  obtain ⟨Ll,hLl⟩:=hl.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨(Ls:ℝ)+(Ll:ℝ)+1,by positivity,?_⟩
  intro κ hκ κ' hκ'
  have hh:=add_le_add (hLs.norm_sub_le hκ hκ') (hLl.norm_sub_le hκ hκ')
  simp only [Real.norm_eq_abs] at hh
  nlinarith [abs_nonneg (κ-κ')]

/-- Substitution of a bounded signed exponent difference into the actual
radial data gives the claimed uniform inverse-p error, not an assumed rate. -/
theorem signed_gap_actual_radial_data :
    ∃C:ℝ,0<C ∧ ∀p θ Θ:ℝ,0<p→0≤Θ→|θ|≤Θ→2*Θ≤p→
      let κ:=1+θ/p
      |massRatioParameter globalSolution κ|+|radialLambda κ-radialLambda 1| ≤ C*Θ/p := by
  obtain ⟨C,hC,hl⟩:=actual_radial_data_lipschitz_near_one
  refine ⟨C,hC,?_⟩
  intro p θ Θ hp hΘ hθ hlarge κ
  have hk:=signed_gap_leading_rates hp hΘ hθ hlarge
  have hh:=hl κ ⟨hk.1,hk.2.1⟩ 1 (by norm_num)
  rw [actual_shape_at_one,sub_zero] at hh
  have hdiff:|κ-1| ≤ Θ/p:=by
    dsimp only [κ]
    rw [add_sub_cancel_left,abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right hθ hp.le
  exact hh.trans (by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hdiff hC.le)

end RadialPower.BoundedGap
