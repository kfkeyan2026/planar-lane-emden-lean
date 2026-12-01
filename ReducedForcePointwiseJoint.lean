import ReducedIntegralPointwiseJoint
import ReducedMovingGradientC1

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
namespace RadialPower.ReducedEquations
open ReducedC1
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Full Frechet differentiation of the literal force at an original
configuration point. Compactness of the angular interval supplies a common
parameter neighbourhood from the genuine pointwise joint C1 circle field. -/
theorem nonlinearForce_C1_and_hasFDerivAt_of_joint_circle
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {p q : ℝ} (hp : 0<p) (hq : 0<q) (R : ℝ)
    (ξ : X → Plane) (u v : X → Plane → ℝ) (t₀ : X)
    (hf : ∀ θ∈Icc (-Real.pi) Real.pi,
      ContDiffAt ℝ 1 (fun z:X×ℝ => actualForceCircleJet ξ R u v z.1 z.2) (t₀,θ)) :
    let F : X×ℝ → ForceCircleJet := fun z => actualForceCircleJet ξ R u v z.1 z.2
    ContDiffAt ℝ 1 (fun t => nonlinearForce p q (u t) (v t) (ξ t) R) t₀ ∧
      HasFDerivAt (fun t => nonlinearForce p q (u t) (v t) (ξ t) R)
        (nonlinearForceDifferential p q R (actualForceCircleJet ξ R u v)
          (fun t θ => movingParameterDerivative F (t,θ)) t₀) t₀ := by
  intro F
  let A : X×ℝ → Plane := fun z => forceJetMap p q (F z,circleNormal z.2)
  have hab : -Real.pi≤Real.pi := by linarith [Real.pi_pos]
  have hA (θ:ℝ) (hθ:θ∈Icc (-Real.pi) Real.pi) : ContDiffAt ℝ 1 A (t₀,θ) :=
    (forceJetMap_contDiff_one hp hq).contDiffAt.comp (t₀,θ)
      ((hf θ hθ).prodMk (circleNormal_contDiff.contDiffAt.comp (t₀,θ) contDiffAt_snd))
  obtain ⟨hc,hd⟩ := compact_interval_C1_and_hasFDerivAt_of_joint A hab hA
  have he : (∫ θ in -Real.pi..Real.pi,
      (fderiv ℝ A (t₀,θ)).comp (ContinuousLinearMap.inl ℝ X ℝ)) =
      ∫ θ in -Real.pi..Real.pi, forceJetParameterDerivative p q (F (t₀,θ))
        (movingParameterDerivative F (t₀,θ)) (circleNormal θ) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    have hθ' : θ∈Icc (-Real.pi) Real.pi := by simpa only [uIcc_of_le hab] using hθ
    have hi : HasFDerivAt (fun t:X => (t,θ)) (ContinuousLinearMap.inl ℝ X ℝ) t₀ :=
      (hasFDerivAt_id t₀).prodMk (hasFDerivAt_const θ t₀)
    have hdF := ((hf θ hθ').differentiableAt (by norm_num)).hasFDerivAt.comp t₀ hi
    have hdA := ((hA θ hθ').differentiableAt (by norm_num)).hasFDerivAt.comp t₀ hi
    exact hdA.unique (forceJetMap_parameter_hasFDerivAt hp hq hdF (circleNormal θ))
  refine ⟨hc.const_smul R,?_⟩
  have hh := hd.const_smul R
  rw [he] at hh
  exact hh

end RadialPower.ReducedEquations
