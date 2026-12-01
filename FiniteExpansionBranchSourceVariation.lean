import FiniteExpansionSourceSecondVariation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

def ComplexPotentialData.weightedRealEvaluation (d : ComplexPotentialData) (r : ℝ) :
    LogProfileSpace →L[ℝ] ℝ :=
  globalLogWeight d.B r • (Complex.reCLM.comp
    (BoundedContinuousFunction.evalCLM ℝ ⟨max r 0,le_max_right r 0⟩))

theorem ComplexPotentialData.weightedRealEvaluation_apply (d : ComplexPotentialData)
    (r : ℝ) (y : LogProfileSpace) :
    d.weightedRealEvaluation r y=weightedProfileReal d y r := rfl

def Solution.ratioSourceV {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ t r : ℝ) : ℝ :=
  (sol.complexPotentialDataV hs).squaredSource (t,(sol.ratioSquaredBranch hs κ (t,0)).2) r

def Solution.ratioSourceU {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ t r : ℝ) : ℝ :=
  (sol.complexPotentialDataU hs).squaredSource
    (t/Real.sqrt κ,(sol.ratioSquaredBranch hs κ (t,0)).1) r

theorem Solution.ratioSignedCurve_contDiffAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) (N : ℕ) :
    ContDiffAt ℝ N (fun t => sol.ratioSquaredBranch hs κ (t,0)) 0 :=
  (sol.ratioSquaredBranch_contDiffAt hs N κ).comp
    (f := fun t : ℝ => (t,(0:ℝ))) 0 (contDiffAt_id.prodMk contDiffAt_const)

theorem Solution.ratioSignedCurve_even {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    (fun t => sol.ratioSquaredBranch hs κ (-t,0)) =ᶠ[𝓝 0]
      (fun t => sol.ratioSquaredBranch hs κ (t,0)) := by
  have hz : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    continuousAt_id.prodMk continuousAt_const
  exact hz.eventually (sol.ratioSquaredBranch_even hs κ)

theorem Solution.ratioSourceV_half_second_deriv {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ r : ℝ) :
    (1/2:ℝ)*iteratedDeriv 2 (fun t => sol.ratioSourceV hs κ t r) 0 =
      Real.exp (sol.v r)*(weightedProfileReal (sol.complexPotentialDataV hs)
        (sol.ratioBranchCoefficient hs κ).2 r-sol.v r^2/2) := by
  let A := ((sol.complexPotentialDataV hs).weightedRealEvaluation r).comp
    (ContinuousLinearMap.snd ℝ LogProfileSpace LogProfileSpace)
  have hh := RadialPower.parameterPower_even_linear_curve_half_second_deriv
    (sol.v r) A (by norm_num : (0:ℝ)≤1) (sol.ratioSignedCurve_contDiffAt hs κ 4)
    (sol.ratioSquaredBranch_zero hs κ) (sol.ratioSignedCurve_even hs κ)
  have he : (fun t => sol.ratioSourceV hs κ t r)=
      (fun t => RadialPower.parameterPower (t^2)
        (sol.v r+A (sol.ratioSquaredBranch hs κ (t,0)))) := rfl
  have hA : A ((1/2:ℝ) • iteratedDeriv 2 (fun t => sol.ratioSquaredBranch hs κ (t,0)) 0)=
      weightedProfileReal (sol.complexPotentialDataV hs) (sol.ratioBranchCoefficient hs κ).2 r := rfl
  simp only [one_mul] at hh
  rw [←he,hA] at hh
  exact hh

theorem Solution.ratioSourceU_half_second_deriv {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) (r : ℝ) :
    (1/2:ℝ)*iteratedDeriv 2 (fun t => sol.ratioSourceU hs κ t r) 0 =
      Real.exp (sol.u r)*(weightedProfileReal (sol.complexPotentialDataU hs)
        (sol.ratioBranchCoefficient hs κ).1 r-sol.u r^2/(2*κ)) := by
  let A := ((sol.complexPotentialDataU hs).weightedRealEvaluation r).comp
    (ContinuousLinearMap.fst ℝ LogProfileSpace LogProfileSpace)
  have hh := RadialPower.parameterPower_even_linear_curve_half_second_deriv
    (sol.u r) A (one_div_pos.mpr hκ).le (sol.ratioSignedCurve_contDiffAt hs κ 4)
    (sol.ratioSquaredBranch_zero hs κ) (sol.ratioSignedCurve_even hs κ)
  have he : (fun t => sol.ratioSourceU hs κ t r)=
      (fun t => RadialPower.parameterPower ((1/κ)*t^2)
        (sol.u r+A (sol.ratioSquaredBranch hs κ (t,0)))) := by
    funext t
    dsimp [Solution.ratioSourceU,ComplexPotentialData.squaredSource,
      ComplexPotentialData.powerArgument,A,ComplexPotentialData.weightedRealEvaluation]
    rw [div_pow,Real.sq_sqrt hκ.le]
    congr 1
    ring
  rw [he]
  have hA : A ((1/2:ℝ) • iteratedDeriv 2 (fun t => sol.ratioSquaredBranch hs κ (t,0)) 0)=
      weightedProfileReal (sol.complexPotentialDataU hs) (sol.ratioBranchCoefficient hs κ).1 r := rfl
  rw [hA] at hh
  convert! hh using 1
  ring

end RadialShooting

#print axioms RadialShooting.Solution.ratioSourceV_half_second_deriv
#print axioms RadialShooting.Solution.ratioSourceU_half_second_deriv
