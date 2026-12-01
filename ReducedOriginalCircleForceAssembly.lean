import ReducedJointSumCircle
import ReducedForcePointwiseJoint
import CorrectionCircleNeighborhood

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.ReducedC1
open ReducedEquations TransportCorrection
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The genuine joint regularity of the original background and correction
fields gives joint circle regularity, the actual sum of circle derivatives,
and differentiation of the literal nonlinear force. The original 3rho
circle and 4rho geometric hypotheses are retained. -/
theorem original_circle_force_from_physical_fields
    {N:ℕ} {Ω:Set E} {K:Set (Fin N→E)} {ρ p q:ℝ}
    (hρ:0<ρ) (hp:0<p) (hq:0<q)
    (hinside:∀ξ∈K,∀j,ball (ξ j) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (PU PV φ ψ:(Fin N→E)→E→ℝ)
    (hB:∀ξ∈K,∀x∈Ω,ContDiffAt ℝ 1 (physicalFullField PU PV) (ξ,x))
    (hC:∀ξ∈K,∀x∈Ω,(∀j,15*ρ/16<‖x-ξ j‖) →
      ContDiffAt ℝ 1 (physicalFullField φ ψ) (ξ,x)) :
    ∀j:Fin N,
    let u:=fun ξ x=>PU ξ x+φ ξ x
    let v:=fun ξ x=>PV ξ x+ψ ξ x
    let FB:(Fin N→E)×ℝ→ForceCircleJet:=fun z=>actualForceCircleJet (fun ξ=>ξ j) (3*ρ) PU PV z.1 z.2
    let FC:(Fin N→E)×ℝ→ForceCircleJet:=fun z=>actualForceCircleJet (fun ξ=>ξ j) (3*ρ) φ ψ z.1 z.2
    let F:(Fin N→E)×ℝ→ForceCircleJet:=fun z=>actualForceCircleJet (fun ξ=>ξ j) (3*ρ) u v z.1 z.2
    (∀ξ∈K,∀θ:ℝ,ContDiffAt ℝ 1 F (ξ,θ) ∧
      HasFDerivAt (fun β=>F (β,θ))
        (movingParameterDerivative FB (ξ,θ)+movingParameterDerivative FC (ξ,θ)) ξ) ∧
    ∀ξ∈K,ContDiffAt ℝ 1 (fun β=>nonlinearForce p q (u β) (v β) (β j) (3*ρ)) ξ ∧
      HasFDerivAt (fun β=>nonlinearForce p q (u β) (v β) (β j) (3*ρ))
        (nonlinearForceDifferential p q (3*ρ) (actualForceCircleJet (fun β=>β j) (3*ρ) u v)
          (fun β θ=>movingParameterDerivative F (β,θ)) ξ) ξ := by
  intro j u v FB FC F
  have hjet (ξ:Fin N→E) (hξ:ξ∈K) (θ:ℝ) : ContDiffAt ℝ 1 F (ξ,θ) ∧
      HasFDerivAt (fun β=>F (β,θ))
        (movingParameterDerivative FB (ξ,θ)+movingParameterDerivative FC (ξ,θ)) ξ := by
    let x:=ξ j+(3*ρ) • circleNormal θ
    have hann:|‖x-ξ j‖-3*ρ|<ρ/8 := by
      simp only [x,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,circleNormal_norm,
        mul_one,abs_of_pos (by positivity : 0<3*ρ),sub_self,abs_zero]
      positivity
    obtain ⟨hb,hfar⟩ := integration_circle_neighborhood_geometry hρ ξ
      (hinside ξ hξ) (hsep ξ hξ) j hann
    have hx:x∈ball x (ρ/8) := mem_ball_self (by positivity)
    have hf i:15*ρ/16<‖x-ξ i‖ := lt_of_lt_of_le (by linarith : 15*ρ/16<2*ρ) ((hfar x hx).2 i)
    exact actualForceCircleJet_sum_of_physical_joint (fun β:Fin N→E=>β j) (3*ρ)
      PU PV φ ψ ξ θ (contDiff_apply ℝ E j).contDiffAt
      (hB ξ hξ x (hb hx)) (hC ξ hξ x (hb hx) hf)
  refine ⟨hjet,?_⟩
  intro ξ hξ
  exact nonlinearForce_C1_and_hasFDerivAt_of_joint_circle hp hq (3*ρ)
    (fun β:Fin N→E=>β j) u v ξ (fun θ _=>(hjet ξ hξ θ).1)

end RadialPower.ReducedC1
