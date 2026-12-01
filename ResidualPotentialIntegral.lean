import ResidualPotentialMajorant
import ResidualIntegralKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set MeasureTheory
namespace RadialPower.Residual
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A true finite-core integral estimate. The integrable exponent is
m-eta>2; the proof never integrates a possibly divergent first moment. -/
theorem core_potential_integral_bound {δ ε R D m η C : ℝ} (ξ : Plane) (F : Plane → ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 0 ≤ R)
    (hη : 0 < η) (hη1 : η < 1) (hηm : η < m-2)
    (hD : 0 ≤ D) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδε : δ ≤ D*ε) (hC : 0 ≤ C)
    (hc : ContinuousOn F (Metric.ball ξ R))
    (hF0 : ∀ x ∈ Metric.ball ξ R, 0 ≤ F x)
    (hF : ∀ x ∈ Metric.ball ξ R,
      δ^2*F x ≤ C*(δ*(‖x-ξ‖/δ)+ε^(m-2))*(1+‖x-ξ‖/δ)^(-m)) :
    IntegrableOn F (Metric.ball ξ R) ∧
      (∫ x in Metric.ball ξ R, F x) ≤
        (C*((R+1)*D^η+1)*decayMass (m-η))*ε^η := by
  let A := C*((R+1)*D^η+1)*ε^η
  let G : Plane → ℝ := fun x => A*((1/δ^2)*(1+‖x-ξ‖/δ)^(-(m-η)))
  have ha : 2 < m-η := by linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hG0 : ∀ x, 0 ≤ G x := by intro x; dsimp [G]; positivity
  have hiG : Integrable G := (integrable_scaled_decay (m-η) δ ξ ha hδ).const_mul A
  have hFG : ∀ x ∈ Metric.ball ξ R, F x ≤ G x := by
    intro x hx
    have hr : 0 ≤ ‖x-ξ‖/δ := div_nonneg (norm_nonneg _) hδ.le
    have hrR : ‖x-ξ‖/δ ≤ R/δ := div_le_div_of_nonneg_right
      (show ‖x-ξ‖ ≤ R from (show ‖x-ξ‖ < R by simpa only [Metric.mem_ball,dist_eq_norm] using hx).le) hδ.le
    exact core_scaled_potential_majorant hδ hδ1 hr hR hrR hη hη1 hηm.le
      hD hε hε1 hδε hC (hF x hx)
  have hiF : IntegrableOn F (Metric.ball ξ R) := by
    apply hiG.integrableOn.mono' (hc.aestronglyMeasurable measurableSet_ball)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hF0 x hx)] using hFG x hx
  refine ⟨hiF,?_⟩
  calc
    _ ≤ ∫ x in Metric.ball ξ R, G x := setIntegral_mono_on hiF hiG.integrableOn measurableSet_ball hFG
    _ ≤ ∫ x, G x := setIntegral_le_integral hiG (Filter.Eventually.of_forall hG0)
    _ = A*decayMass (m-η) := by
      dsimp [G]
      rw [integral_const_mul,integral_scaled_decay (m-η) δ ξ ha hδ]
    _ = _ := by dsimp [A]; ring

end RadialPower.Residual
