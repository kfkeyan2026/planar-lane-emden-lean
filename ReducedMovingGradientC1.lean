import ReducedBCFJointC1
import ReducedCircleFlux

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace RadialPower.ReducedC1

variable {X E Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The parameter part of the actual full derivative of a moving field. -/
def movingParameterDerivative (F : X × ℝ → Y) (z : X × ℝ) : X →L[ℝ] Y :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ X ℝ)

/-- Joint C1 in the ambient variables supplies both the genuine parameter
derivative and its joint operator-norm continuity along a moving curve. -/
theorem moving_family_parameter_jets
    {S : Set X} {Ω : Set E} {I : Set ℝ} (hS : IsOpen S) (hΩ : IsOpen Ω)
    (f : X × E → Y) (hf : ContDiffOn ℝ 1 f (S ×ˢ Ω))
    (χ : X × ℝ → E)
    (hχ : ∀ z ∈ S ×ˢ I, ContDiffAt ℝ 1 χ z)
    (hχΩ : ∀ z ∈ S ×ˢ I, χ z ∈ Ω) :
    let F : X × ℝ → Y := fun z => f (z.1,χ z)
    ContDiffOn ℝ 1 F (S ×ˢ I) ∧
      ContinuousOn (movingParameterDerivative F) (S ×ˢ I) ∧
      ∀ t ∈ S, ∀ θ ∈ I,
        HasFDerivAt (fun a => F (a,θ)) (movingParameterDerivative F (t,θ)) t := by
  dsimp only
  let F : X × ℝ → Y := fun z => f (z.1,χ z)
  have hFat : ∀ z ∈ S ×ˢ I, ContDiffAt ℝ 1 F z := by
    intro z hz
    exact (hf.contDiffAt ((hS.prod hΩ).mem_nhds ⟨hz.1,hχΩ z hz⟩)).comp z
      (contDiffAt_fst.prodMk (hχ z hz))
  refine ⟨fun z hz => (hFat z hz).contDiffWithinAt, ?_, ?_⟩
  · intro z hz
    exact ((hFat z hz).continuousAt_fderiv (by norm_num)).clm_comp
      continuousAt_const |>.continuousWithinAt
  · intro t ht θ hθ
    have hline : HasFDerivAt (fun a : X => (a,θ))
        (ContinuousLinearMap.inl ℝ X ℝ) t := by
      simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using
        ((ContinuousLinearMap.inl ℝ X ℝ).hasFDerivAt (x:=t)).add_const ((0:X),θ)
    exact ((hFat (t,θ) ⟨ht,hθ⟩).differentiableAt (by norm_num)).hasFDerivAt.comp t hline

end RadialPower.ReducedC1

namespace RadialPower.ReducedEquations
open ProjectionBoundaryGeometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem circleNormal_contDiff : ContDiff ℝ 1 circleNormal := by
  exact coordinatesToPlane.contDiff.comp (Real.contDiff_cos.prodMk Real.contDiff_sin)

variable {X Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Moving-circle evaluation retains true configuration C1 and a jointly
continuous parameter derivative, for use under the circle integral. -/
theorem moving_circle_family_parameter_jets
    {S : Set X} {Ω : Set Plane} {I : Set ℝ} (hS : IsOpen S) (hΩ : IsOpen Ω)
    (f : X × Plane → Y) (hf : ContDiffOn ℝ 1 f (S ×ˢ Ω))
    (ξ : X → Plane) (hξ : ContDiffOn ℝ 1 ξ S) (R : ℝ)
    (hcircle : ∀ t ∈ S, ∀ θ ∈ I, ξ t+R • circleNormal θ ∈ Ω) :
    let F : X × ℝ → Y := fun z => f (z.1,ξ z.1+R • circleNormal z.2)
    ContDiffOn ℝ 1 F (S ×ˢ I) ∧
      ContinuousOn (ReducedC1.movingParameterDerivative F) (S ×ˢ I) ∧
      ∀ t ∈ S, ∀ θ ∈ I,
        HasFDerivAt (fun a => F (a,θ)) (ReducedC1.movingParameterDerivative F (t,θ)) t := by
  apply ReducedC1.moving_family_parameter_jets hS hΩ f hf
    (fun z => ξ z.1+R • circleNormal z.2)
  · intro z hz
    exact ((hξ.contDiffAt (hS.mem_nhds hz.1)).comp z contDiffAt_fst).add
      ((circleNormal_contDiff.contDiffAt.comp z contDiffAt_snd).const_smul R)
  · intro z hz
    exact hcircle z.1 hz.1 z.2 hz.2

end RadialPower.ReducedEquations
