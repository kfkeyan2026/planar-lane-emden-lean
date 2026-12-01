import FiniteExpansionCoefficientEquation
import FiniteExpansionFirstCorrector

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

theorem ComplexPotentialData.exp_weightedProfile_integrable (d : ComplexPotentialData)
    (y : LogProfileSpace) :
    IntegrableOn (fun r => radialSourceWeight r*|Real.exp (d.base r)*weightedProfileReal d y r|)
      (Ioi 0) := by
  have hc := (radialSourceWeight_continuous.continuousOn.mul
    ((Real.continuous_exp.comp_continuousOn d.base_continuous).mul
      (weightedProfileReal_continuous d y)).abs).mono Ioi_subset_Ici_self
  have hi := (d.base_moment_integrable 1).const_mul ‖y‖
  apply hi.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change ‖radialSourceWeight r*|Real.exp (d.base r)*weightedProfileReal d y r|‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (radialSourceWeight_nonneg hr.le) (abs_nonneg _)),
    abs_mul,abs_of_pos (Real.exp_pos _)]
  have hb := mul_le_mul_of_nonneg_left (weightedProfileReal_bound d y hr.le)
    (mul_nonneg (radialSourceWeight_nonneg hr.le) (Real.exp_pos (d.base r)).le)
  simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hb

theorem radialSourceWeight_abs_sub_integrable {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hfi : IntegrableOn (fun r => radialSourceWeight r*|f r|) (Ioi 0))
    (hgi : IntegrableOn (fun r => radialSourceWeight r*|g r|) (Ioi 0)) :
    IntegrableOn (fun r => radialSourceWeight r*|f r-g r|) (Ioi 0) := by
  have hc := (radialSourceWeight_continuous.continuousOn.mul (hf.sub hg).abs).mono Ioi_subset_Ici_self
  apply (hfi.add hgi).mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change ‖radialSourceWeight r*|f r-g r|‖ ≤ radialSourceWeight r*|f r|+radialSourceWeight r*|g r|
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (radialSourceWeight_nonneg hr.le) (abs_nonneg _))]
  simpa only [mul_add] using mul_le_mul_of_nonneg_left (abs_sub (f r) (g r))
    (radialSourceWeight_nonneg hr.le)

def Solution.coefficientSourceV {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ r : ℝ) : ℝ := Real.exp (sol.v r)*
      (weightedProfileReal (sol.complexPotentialDataV hs) (sol.ratioBranchCoefficient hs κ).2 r-sol.v r^2/2)

def Solution.coefficientSourceU {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ r : ℝ) : ℝ := Real.exp (sol.u r)*
      (weightedProfileReal (sol.complexPotentialDataU hs) (sol.ratioBranchCoefficient hs κ).1 r-sol.u r^2/(2*κ))

theorem Solution.coefficientSources_continuous {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    ContinuousOn (sol.coefficientSourceV hs κ) (Ici 0) ∧
      ContinuousOn (sol.coefficientSourceU hs κ) (Ici 0) := by
  exact ⟨(Real.continuous_exp.comp_continuousOn sol.equation_v.continuous).mul
    ((weightedProfileReal_continuous _ _).sub ((sol.equation_v.continuous.pow 2).div_const 2)),
    (Real.continuous_exp.comp_continuousOn sol.equation_u.continuous).mul
    ((weightedProfileReal_continuous _ _).sub ((sol.equation_u.continuous.pow 2).div_const (2*κ)))⟩

theorem Solution.coefficientSources_integrable {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    IntegrableOn (fun r => radialSourceWeight r*|sol.coefficientSourceV hs κ r|) (Ioi 0) ∧
      IntegrableOn (fun r => radialSourceWeight r*|sol.coefficientSourceU hs κ r|) (Ioi 0) := by
  have hV := (sol.complexPotentialDataV hs).exp_weightedProfile_integrable
    (sol.ratioBranchCoefficient hs κ).2
  have hU := (sol.complexPotentialDataU hs).exp_weightedProfile_integrable
    (sol.ratioBranchCoefficient hs κ).1
  have hforce := sol.corrector_forcing_integrable hs κ
  have hiV := radialSourceWeight_abs_sub_integrable
    ((Real.continuous_exp.comp_continuousOn sol.equation_v.continuous).mul
      (weightedProfileReal_continuous _ _)) (correctorForcingX_continuous sol) hV hforce.1
  have hiU := radialSourceWeight_abs_sub_integrable
    ((Real.continuous_exp.comp_continuousOn sol.equation_u.continuous).mul
      (weightedProfileReal_continuous _ _)) (correctorForcingY_continuous sol κ) hU hforce.2
  constructor
  · apply hiV.congr_fun _ measurableSet_Ioi
    intro r _
    dsimp [Solution.coefficientSourceV,correctorForcingX]
    congr 2
    ring
  · apply hiU.congr_fun _ measurableSet_Ioi
    intro r _
    dsimp [Solution.coefficientSourceU,correctorForcingY]
    congr 2
    ring

end RadialShooting

#print axioms RadialShooting.ComplexPotentialData.exp_weightedProfile_integrable
#print axioms RadialShooting.Solution.coefficientSources_integrable
