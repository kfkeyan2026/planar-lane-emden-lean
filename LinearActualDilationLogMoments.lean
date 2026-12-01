import LinearDilationLogMoment
import LinearLogSourceTail
import MatchingRadialJacobian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
namespace RadialPower.ProjectedLinear

/-- Both actual finite-mass profiles supply all logarithmic integrability
and endpoint hypotheses of integration by parts. -/
theorem actual_radial_dilation_log_moments {s : ℝ} (sol : Solution s) (hi : FiniteMass sol) :
    (IntegrableOn (fun r => (r*Real.log r)*Real.exp (sol.u r)*(2+r*sol.du r)) (Ioi 0) ∧
      (∫r in Ioi 0,(r*Real.log r)*Real.exp (sol.u r)*(2+r*sol.du r)) =
        -(∫r in Ioi 0,r*Real.exp (sol.u r))) ∧
    (IntegrableOn (fun r => (r*Real.log r)*Real.exp (sol.v r)*(2+r*sol.dv r)) (Ioi 0) ∧
      (∫r in Ioi 0,(r*Real.log r)*Real.exp (sol.v r)*(2+r*sol.dv r)) =
        -(∫r in Ioi 0,r*Real.exp (sol.v r))) := by
  have hlog := actual_entire_log_source_inputs sol hi
  obtain ⟨C,hC⟩ := dilation_bounded sol hi
  have hbU : ∃ C : ℝ,∀ r≥0,|2+r*sol.du r| ≤ C := ⟨C,fun r hr => by
    simpa only [←(dilation_values sol hr).1] using (hC r hr).1⟩
  have hbV : ∃ C : ℝ,∀ r≥0,|2+r*sol.dv r| ≤ C := ⟨C,fun r hr => by
    simpa only [←(dilation_values sol hr).2] using (hC r hr).2⟩
  exact ⟨radial_dilation_log_integral sol.equation_u.continuous sol.equation_u.continuous_slope
    sol.equation_u.derivative hi.1 hlog.1.1 hbU hlog.1.2,
    radial_dilation_log_integral sol.equation_v.continuous sol.equation_v.continuous_slope
    sol.equation_v.derivative hi.2 hlog.2.1 hbV hlog.2.2⟩

theorem actual_plane_dilation_log_moments {s : ℝ} (sol : Solution s) (hi : FiniteMass sol) :
    (Integrable (fun x : MassPlane => Real.log ‖x‖*Real.exp (sol.u ‖x‖)*(2+‖x‖*sol.du ‖x‖)) ∧
      (∫x : MassPlane,Real.log ‖x‖*Real.exp (sol.u ‖x‖)*(2+‖x‖*sol.du ‖x‖)) =
        -(2*Real.pi)*(∫r in Ioi 0,r*Real.exp (sol.u r))) ∧
    (Integrable (fun x : MassPlane => Real.log ‖x‖*Real.exp (sol.v ‖x‖)*(2+‖x‖*sol.dv ‖x‖)) ∧
      (∫x : MassPlane,Real.log ‖x‖*Real.exp (sol.v ‖x‖)*(2+‖x‖*sol.dv ‖x‖)) =
        -(2*Real.pi)*(∫r in Ioi 0,r*Real.exp (sol.v r))) := by
  have hh := actual_radial_dilation_log_moments sol hi
  constructor
  · constructor
    · apply (entire_plane_radial_integrable_iff (fun r => Real.log r*Real.exp (sol.u r)*(2+r*sol.du r))).mpr
      simpa only [mul_assoc] using hh.1.1
    · rw [entire_plane_radial_integral (fun r => Real.log r*Real.exp (sol.u r)*(2+r*sol.du r))]
      simp only [←mul_assoc,hh.1.2,mul_neg,neg_mul]
  · constructor
    · apply (entire_plane_radial_integrable_iff (fun r => Real.log r*Real.exp (sol.v r)*(2+r*sol.dv r))).mpr
      simpa only [mul_assoc] using hh.2.1
    · rw [entire_plane_radial_integral (fun r => Real.log r*Real.exp (sol.v r)*(2+r*sol.dv r))]
      simp only [←mul_assoc,hh.2.2,mul_neg,neg_mul]

theorem canonical_dilation_log_moments {κ : ℝ} (hκ : 0 < κ) :
    let sol := globalSolution (massRatioParameter globalSolution κ)
    (Integrable (fun x : MassPlane => Real.log ‖x‖*Real.exp (sol.v ‖x‖)*(2+‖x‖*sol.dv ‖x‖)) ∧
      (∫x : MassPlane,Real.log ‖x‖*Real.exp (sol.v ‖x‖)*(2+‖x‖*sol.dv ‖x‖)) =
        -(2*Real.pi)*Matching.radialA κ) ∧
    (Integrable (fun x : MassPlane => Real.log ‖x‖*Real.exp (sol.u ‖x‖)*(2+‖x‖*sol.du ‖x‖)) ∧
      (∫x : MassPlane,Real.log ‖x‖*Real.exp (sol.u ‖x‖)*(2+‖x‖*sol.du ‖x‖)) =
        -(2*Real.pi)*Matching.radialB κ) := by
  have hh := actual_plane_dilation_log_moments
    (globalSolution (massRatioParameter globalSolution κ)) (massRatioParameter_spec globalSolution hκ).1
  exact ⟨hh.2,hh.1⟩

end RadialPower.ProjectedLinear
