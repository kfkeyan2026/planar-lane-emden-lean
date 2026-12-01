import LinearPlaneLpRotation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace RadialPower.ProjectedLinear
local notation "μ" => Measure.prod (volume:Measure ℝ) (volume:Measure ℝ)
variable (p:ℝ≥0∞) [Fact (1 ≤ p)]

/-- Rotation conjugation of a genuine Lp operator, with the inverse
rotation on the output. -/
def planeRotatedLpOperator (T:Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (θ:ℝ) :
    Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  (planeRotationLp p (-θ)).toContinuousLinearMap.comp
    (T.comp (planeRotationLp p θ).toContinuousLinearMap)

theorem planeRotatedLpOperator_apply (T:Lp ℝ p μ →L[ℝ] Lp ℝ p μ)
    (θ:ℝ) (f:Lp ℝ p μ) :
    planeRotatedLpOperator p T θ f=planeRotationLp p (-θ) (T (planeRotationLp p θ f)) := rfl

theorem planeRotatedLpOperator_norm_apply_le (T:Lp ℝ p μ →L[ℝ] Lp ℝ p μ)
    (θ:ℝ) (f:Lp ℝ p μ) :
    ‖planeRotatedLpOperator p T θ f‖ ≤ ‖T‖*‖f‖ := by
  rw [planeRotatedLpOperator_apply,planeRotationLp_norm]
  simpa only [planeRotationLp_norm] using T.le_opNorm (planeRotationLp p θ f)

theorem planeRotatedLpOperator_norm_le (T:Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (θ:ℝ) :
    ‖planeRotatedLpOperator p T θ‖ ≤ ‖T‖ :=
  (planeRotatedLpOperator p T θ).opNorm_le_bound (norm_nonneg _) (planeRotatedLpOperator_norm_apply_le p T θ)

/-- Joint strong continuity follows from actual rotation pullback; no
operator-norm continuity of the rotation family is assumed or asserted. -/
theorem planeRotatedLpOperator_joint_continuous (hp:p≠⊤)
    (T:Lp ℝ p μ →L[ℝ] Lp ℝ p μ) :
    Continuous (fun q:ℝ×Lp ℝ p μ=>planeRotatedLpOperator p T q.1 q.2) := by
  have hi:Continuous (fun q:ℝ×Lp ℝ p μ=>T (planeRotationLp p q.1 q.2)):=
    T.continuous.comp (planeRotationLp_joint_continuous p hp)
  exact hi.compMeasurePreservingLp
    (planeRotationContinuous_continuous.comp continuous_fst.neg)
    (fun q=>planeRotation_measurePreserving (-q.1)) hp

theorem planeRotatedLpOperator_strong_continuous (hp:p≠⊤)
    (T:Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (f:Lp ℝ p μ) :
    Continuous (fun θ=>planeRotatedLpOperator p T θ f) := by
  have hi:Continuous (fun θ:ℝ=>T (planeRotationLp p θ f)):=
    T.continuous.comp (planeRotationLp_strong_continuous p hp f)
  exact hi.compMeasurePreservingLp
    (planeRotationContinuous_continuous.comp continuous_neg)
    (fun θ=>planeRotation_measurePreserving (-θ)) hp

end RadialPower.ProjectedLinear
