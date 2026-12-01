import NonlinearBanachContraction
import NonlinearExponentialSmallness
import NonlinearFixedPointContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set
namespace RadialPower.NonlinearFixedPoint
open ProjectionCell
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The radius and threshold are fixed before p, kappa, the inverse, the
residual, and the nonlinearity. Banach's theorem produces the actual unique
correction in the exponentially small ball. These are transparent abstract
norm interfaces; manuscript-level instantiation is a separate result. -/
theorem uniform_inverse_nonlinear_contraction {k₀ k₁ η C₀ CL CR CN : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hη : 0 < η) (hC₀ : 0 < C₀)
    (hCL : 0 ≤ CL) (hCR : 0 ≤ CR) (hCN : 0 ≤ CN) :
    ∃ P M : ℝ, 0 < P ∧ 0 < M ∧ ∀ p κ : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
      let a := (Real.exp (-(p*concentrationRate κ)))^η
      0 < a ∧ M*a ≤ C₀/p ∧
      ∀ L : F →L[ℝ] E, ∀ R : F, ∀ N : E → F,
      ‖L‖ ≤ CL*p → ‖R‖ ≤ CR*a/p →
      (∀ w : E, ‖w‖ ≤ M*a → ‖N w‖ ≤ CN*p*‖w‖^2) →
      (∀ w z : E, ‖w‖ ≤ M*a → ‖z‖ ≤ M*a → ‖N w-N z‖ ≤ CN*p*(M*a)*‖w-z‖) →
      ∃ w : E, ‖w‖ ≤ M*a ∧ L (-R+N w)=w ∧
        ∀ z : E, ‖z‖ ≤ M*a → L (-R+N z)=z → z=w := by
  let M : ℝ := 2*CL*CR+1
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨P,hP,hh⟩ := actual_concentration_contraction_threshold hk₀ hk hη hM
    (show 0 ≤ CL*CN*M by positivity) hC₀
  refine ⟨P,M,hP,hM,?_⟩
  intro p κ hp hκ
  have hp0 : 0 < p := hP.trans_le hp
  obtain ⟨ha,hrad,hsmall⟩ := hh p κ hp hκ
  dsimp only
  refine ⟨ha,hrad,?_⟩
  intro L R N hL hR hN hLip
  apply inverse_nonlinear_fixed_point_scaled L R N hp0 ha hM hCL hCR hCN hL hR
  · dsimp [M]
    linarith
  · exact hsmall
  · exact hN
  · exact hLip

end RadialPower.NonlinearFixedPoint
