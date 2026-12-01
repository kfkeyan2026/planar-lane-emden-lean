import ReducedCircleJetFromJointField
import CorrectionCircleNeighborhood
import ReducedC1ForceConfiguration

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BoundedContinuousFunction
namespace RadialPower.ReducedC1
open ReducedEquations TransportCorrection ProjectedLinear
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The strengthened original donor family yields genuine configuration
derivatives of the complete correction jet on the original integration
circles, including boundary points of the original compact set. -/
theorem original_circle_correction_parameter_jets
    {N : ℕ} {Ω : Set Plane} {K : Set (Fin N → Plane)}
    {ρ : ℝ} (hρ : 0<ρ)
    (hinside : ∀ ξ∈K,∀ j,ball (ξ j) (4*ρ)⊆Ω)
    (hsep : ∀ ξ∈K,∀ i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (Z : (Fin N → Plane) → ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ))
    (hj : ∀ ξ∈K,∀ x∈Ω,(∀ j,15*ρ/16 < ‖x-ξ j‖) →
      ContDiffAt ℝ 1 (fun z:(Fin N → Plane)×Plane =>
        ((closedDatumExtension (Z z.1).1.1 z.2,closedDatumExtension (Z z.1).1.2 z.2),
         (DeGiorgi.smoothGradField (closedDatumExtension (Z z.1).1.1) z.2,
          DeGiorgi.smoothGradField (closedDatumExtension (Z z.1).1.2) z.2))) (ξ,x))
    (i : Fin N) :
    let F : (Fin N → Plane)×ℝ → ForceCircleJet := fun z =>
      actualForceCircleJet (fun ξ:Fin N → Plane => ξ i) (3*ρ)
        (fun ξ => closedDatumExtension (Z ξ).1.1)
        (fun ξ => closedDatumExtension (Z ξ).1.2) z.1 z.2
    ContDiffOn ℝ 1 F (K×ˢ(univ:Set ℝ)) ∧
      ContinuousOn (movingParameterDerivative F) (K×ˢ(univ:Set ℝ)) ∧
      ∀ ξ∈K,∀ θ:ℝ,
        HasFDerivAt (fun β => F (β,θ)) (movingParameterDerivative F (ξ,θ)) ξ := by
  apply circle_jet_from_pointwise_joint_field ρ i
    (fun z:(Fin N → Plane)×Plane =>
      ((closedDatumExtension (Z z.1).1.1 z.2,closedDatumExtension (Z z.1).1.2 z.2),
       (DeGiorgi.smoothGradField (closedDatumExtension (Z z.1).1.1) z.2,
        DeGiorgi.smoothGradField (closedDatumExtension (Z z.1).1.2) z.2)))
  intro ξ hξ θ
  let x := ξ i+(3*ρ) • circleNormal θ
  have hann : |‖x-ξ i‖-3*ρ|<ρ/8 := by
    simp only [x,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,circleNormal_norm,
      mul_one,abs_of_pos (by positivity : 0<3*ρ),sub_self,abs_zero]
    positivity
  obtain ⟨hb,hfar⟩ := integration_circle_neighborhood_geometry hρ ξ
    (hinside ξ hξ) (hsep ξ hξ) i hann
  have hx : x∈ball x (ρ/8) := mem_ball_self (by positivity)
  exact hj ξ hξ x (hb hx) (fun j => lt_of_lt_of_le (by linarith : 15*ρ/16<2*ρ)
    ((hfar x hx).2 j))

end RadialPower.ReducedC1
