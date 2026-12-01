import RefinedFullForceComparison
import ReducedCanonicalStressPointwiseIntegrated

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff Interval

namespace RadialPower.ReducedEquations

open ReducedC1

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem full_circle_stress_C1_hasFDerivAt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    (L : X × ℝ → ForceCircleJet) (R : ℝ) (t₀ : X)
    (hL : ∀ θ ∈ Icc (-Real.pi) Real.pi,
      ContDiffAt ℝ 1 L (t₀, θ)) :
    ContDiffAt ℝ 1
        (fun t => circleStressPairFlux R (fun θ => (L (t, θ)).2)) t₀ ∧
      HasFDerivAt
        (fun t => circleStressPairFlux R (fun θ => (L (t, θ)).2))
        (circleStressDifferential R (fun t θ => (L (t, θ)).2)
          (fun t θ =>
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (E × E)).comp
              (movingParameterDerivative L (t, θ))) t₀) t₀ := by
  have hA :
      ∀ θ ∈ Icc (-Real.pi) Real.pi,
        ContDiffAt ℝ 1 (fun z : X × ℝ => (L z).2) (t₀, θ) := by
    intro θ hθ
    exact contDiffAt_snd.comp (t₀, θ) (hL θ hθ)
  have hDA :
      ∀ θ ∈ Icc (-Real.pi) Real.pi,
        movingParameterDerivative (fun z : X × ℝ => (L z).2) (t₀, θ) =
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (E × E)).comp
            (movingParameterDerivative L (t₀, θ)) := by
    intro θ hθ
    have hsnd :
        HasFDerivAt
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (E × E))
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (E × E))
          (L (t₀, θ)) :=
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (E × E)).hasFDerivAt
    have hcomp :
        HasFDerivAt (fun z : X × ℝ => (L z).2)
          ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (E × E)).comp
            (fderiv ℝ L (t₀, θ))) (t₀, θ) :=
      hsnd.comp (t₀, θ)
        ((hL θ hθ).differentiableAt (by norm_num)).hasFDerivAt
    simp only [movingParameterDerivative, hcomp.fderiv,
      ContinuousLinearMap.comp_assoc]
  have hdiff :
      circleStressDifferential R (fun t θ => (L (t, θ)).2)
          (fun t θ =>
            movingParameterDerivative (fun z : X × ℝ => (L z).2) (t, θ)) t₀ =
        circleStressDifferential R (fun t θ => (L (t, θ)).2)
          (fun t θ =>
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (E × E)).comp
              (movingParameterDerivative L (t, θ))) t₀ := by
    unfold circleStressDifferential nonlinearForceDifferential
    apply congrArg (fun Z : X →L[ℝ] E => R • Z)
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    dsimp only
    rw [hDA θ hθ]
  have h :=
    circleStress_C1_and_hasFDerivAt_of_joint
      (fun z : X × ℝ => (L z).2) R t₀ hA
  dsimp only at h
  rw [hdiff] at h
  simpa only [circleStressPairFlux] using h

end RadialPower.ReducedEquations
