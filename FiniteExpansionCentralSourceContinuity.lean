import FiniteExpansionCentralLinearSource
import FiniteExpansionLocalPotentialDerivative
import SourceCentralActual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

theorem Solution.ratioCentralSourceCoefficientV_formula {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ r : ℝ) :
    sol.ratioCentralSourceCoefficientV hs κ r =
      Real.exp (sol.v r)*
        (weightedProfileReal (sol.complexPotentialDataV hs) (sol.ratioCentralCoefficient hs κ).2 r+
          weightedProfileReal (sol.complexPotentialDataV hs) (sol.ratioCentralDerivative hs κ 0).2 r*
            (weightedProfileReal (sol.complexPotentialDataV hs) (sol.ratioBranchCoefficient hs κ).2 r-
              sol.v r^2/2-sol.v r)) := by
  let A := ((sol.complexPotentialDataV hs).weightedRealEvaluation r).comp
    (ContinuousLinearMap.snd ℝ LogProfileSpace LogProfileSpace)
  have hh := RadialPower.parameterPower_central_linear_half_second_deriv
    (by norm_num : (0:ℝ)≤1) (sol.ratioSquaredBranch_contDiffAt hs 4 κ)
    (sol.ratioSquaredBranch_zero hs κ) (sol.ratioSquaredBranch_even hs κ) (sol.v r) A
  simp only [one_mul] at hh
  convert! hh using 1

theorem Solution.ratioCentralSourceCoefficientU_formula {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) (r : ℝ) :
    sol.ratioCentralSourceCoefficientU hs κ r =
      Real.exp (sol.u r)*
        (weightedProfileReal (sol.complexPotentialDataU hs) (sol.ratioCentralCoefficient hs κ).1 r+
          weightedProfileReal (sol.complexPotentialDataU hs) (sol.ratioCentralDerivative hs κ 0).1 r*
            (weightedProfileReal (sol.complexPotentialDataU hs) (sol.ratioBranchCoefficient hs κ).1 r-
              (1/κ)*sol.u r^2/2-(1/κ)*sol.u r)) := by
  let A := ((sol.complexPotentialDataU hs).weightedRealEvaluation r).comp
    (ContinuousLinearMap.fst ℝ LogProfileSpace LogProfileSpace)
  have hh := RadialPower.parameterPower_central_linear_half_second_deriv
    (one_div_pos.mpr hκ).le (sol.ratioSquaredBranch_contDiffAt hs 4 κ)
    (sol.ratioSquaredBranch_zero hs κ) (sol.ratioSquaredBranch_even hs κ) (sol.u r) A
  have he : (fun t τ => (sol.complexPotentialDataU hs).squaredSource
      (sol.ratioCentralPotentialChartU hs κ (t,τ)) r)=
      (fun t τ => RadialPower.parameterPower ((1/κ)*t^2)
        (sol.u r+A (sol.ratioSquaredBranch hs κ (t,τ)))) := by
    funext t τ
    dsimp [Solution.ratioCentralPotentialChartU,ComplexPotentialData.squaredSource]
    rw [div_pow,Real.sq_sqrt hκ.le]
    congr 1
    ring
  change (1/2:ℝ)*iteratedDeriv 2 (fun t => deriv (fun τ =>
    (sol.complexPotentialDataU hs).squaredSource (sol.ratioCentralPotentialChartU hs κ (t,τ)) r) 0) 0 = _
  have he' (t τ : ℝ) := congrFun (congrFun he t) τ
  simp_rw [he']
  convert! hh using 1

theorem Solution.ratioCentralSourceCoefficients_continuousOn {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    ContinuousOn (sol.ratioCentralSourceCoefficientV hs κ) (Ici 0) ∧
      ContinuousOn (sol.ratioCentralSourceCoefficientU hs κ) (Ici 0) := by
  constructor
  · change ContinuousOn (fun r => sol.ratioCentralSourceCoefficientV hs κ r) (Ici 0)
    simp_rw [sol.ratioCentralSourceCoefficientV_formula hs κ]
    exact (Real.continuous_exp.comp_continuousOn sol.equation_v.continuous).mul
      ((weightedProfileReal_continuous _ _).add ((weightedProfileReal_continuous _ _).mul
        (((weightedProfileReal_continuous _ _).sub ((sol.equation_v.continuous.pow 2).div_const 2)).sub
          sol.equation_v.continuous)))
  · change ContinuousOn (fun r => sol.ratioCentralSourceCoefficientU hs κ r) (Ici 0)
    simp_rw [sol.ratioCentralSourceCoefficientU_formula hs hκ]
    exact (Real.continuous_exp.comp_continuousOn sol.equation_u.continuous).mul
      ((weightedProfileReal_continuous _ _).add ((weightedProfileReal_continuous _ _).mul
        (((weightedProfileReal_continuous _ _).sub
          ((continuousOn_const.mul (sol.equation_u.continuous.pow 2)).div_const 2)).sub
          (continuousOn_const.mul sol.equation_u.continuous))))

theorem ComplexPotentialData.centralSource_continuousOn_eventually (d : ComplexPotentialData)
    {Γ : ℝ×ℝ → ComplexPotentialData.SquaredProfileParameter}
    (hΓ : ContDiffAt ℝ 1 Γ 0) (hzero : Γ 0=0) :
    ∀ᶠ z in 𝓝 0, ContinuousOn (d.centralSource Γ z) (Ici 0) := by
  have hsmall : ∀ᶠ z in 𝓝 0, (Γ z).1^2 < 1 := by
    have hc := hΓ.continuousAt.fst.pow 2
    have hb : (Γ 0).1^2 < 1 := by rw [hzero]; norm_num
    exact hc.eventually (Iio_mem_nhds hb)
  filter_upwards [hΓ.eventually (by simp),hsmall] with z hz hs
  have hd : DifferentiableAt ℝ (fun τ => Γ (z.1,τ)) z.2 :=
    (hz.comp (f := fun τ : ℝ => (z.1,τ)) z.2
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  exact d.squaredSource_curve_deriv_continuousOn hd hs

end RadialShooting

#print axioms RadialShooting.Solution.ratioCentralSourceCoefficientV_formula
#print axioms RadialShooting.Solution.ratioCentralSourceCoefficientU_formula
#print axioms RadialShooting.Solution.ratioCentralSourceCoefficients_continuousOn
#print axioms RadialShooting.ComplexPotentialData.centralSource_continuousOn_eventually
