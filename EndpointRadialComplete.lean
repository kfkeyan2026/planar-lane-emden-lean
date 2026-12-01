import EndpointPlanarUniqueness
import EndpointPlanarParameter
import EndpointRadialSmallMass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ENNReal
noncomputable section

namespace EndpointRadial

/-- Literal outside-the-integral scaling, with infinity retained. -/
theorem massB_eq_scaled_integral {tau : ℝ} (sol : Solution tau) (htau : 0 ≤ tau) :
    massB sol = ENNReal.ofReal tau * extendedRadialMass sol.z := by
  unfold massB extendedRadialMass
  have he : (fun r : ℝ => ENNReal.ofReal (r*(tau*Real.exp (sol.z r)))) =
      (fun r => ENNReal.ofReal tau * ENNReal.ofReal (r*Real.exp (sol.z r))) := by
    funext r
    rw [show r*(tau*Real.exp (sol.z r))=tau*(r*Real.exp (sol.z r)) by ring,
      ENNReal.ofReal_mul htau]
  rw [he,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- All clauses of manuscript Lemma 6.11, for the explicitly constructed
family. This is a conclusion record, never an assumed hypothesis. -/
structure EndpointConclusion (tau : ℝ) (htau : 0 ≤ tau) (sol : Solution tau) : Prop where
  planar_C2 : ContDiff ℝ 2 (fun x : Plane => sol.z ‖x‖) ∧
    ContDiff ℝ 2 (fun x : Plane => sol.w ‖x‖)
  planar_PDE : ∀ x : Plane,
    -Laplacian.laplacian (fun y : Plane => sol.z ‖y‖) x=Real.exp (sol.w ‖x‖) ∧
    -Laplacian.laplacian (fun y : Plane => sol.w ‖y‖) x=tau*Real.exp (sol.z ‖x‖)
  planar_unique : ∀ other : PlanarSolution tau, ∀ x,
    sol.z ‖x‖=other.z x ∧ sol.w ‖x‖=other.w x
  actual_initial_data : sol.z 0=0 ∧ sol.w 0=0 ∧ deriv sol.z 0=0 ∧ deriv sol.w 0=0
  quadratic_bounds : ∀ r ≥ 0, -r^2/4 ≤ sol.z r ∧ sol.z r ≤ 0 ∧
    -tau*r^2/4 ≤ sol.w r ∧ sol.w r ≤ 0
  C2_parameter_continuity : ∀ R ≥ 0, ∀ eps > 0,
    ∃ delta > 0, ∀ sigma (hsigma : 0 ≤ sigma), |tau-sigma| < delta →
      ∀ x : Plane, ‖x‖ ≤ R →
        pairC2Distance sol (globalSolution sigma hsigma) x < eps
  actual_mass : massB sol=ENNReal.ofReal tau*extendedRadialMass sol.z
  positive_finite_mass_unique : ∀ sigma (hsigma : 0 ≤ sigma),
    0 < massB sol → massB sol ≠ ⊤ →
      massB sol=massB (globalSolution sigma hsigma) → tau=sigma
  small_mass : 0 < massB sol → massB sol ≤ 2 →
    extendedRadialMass sol.w=⊤ ∧
      IntegrableOn (fun r => r*(1+|Real.log r|)*Real.exp (sol.z r)) (Ioi 0)
  gaussian_at_zero : tau=0 → ∀ r ≥ 0, sol.z r= -r^2/4 ∧ sol.w r=0
  mass_at_zero : tau=0 → massB sol=0

theorem manuscript_endpoint_radial_ivp (tau : ℝ) (htau : 0 ≤ tau) :
    EndpointConclusion tau htau (globalSolution tau htau) := by
  let sol := globalSolution tau htau
  refine {
    planar_C2 := sol.planar_contDiff_two htau
    planar_PDE := sol.planar_equations htau
    planar_unique := ?_
    actual_initial_data := ?_
    quadratic_bounds := sol.quadratic_bounds htau
    C2_parameter_continuity := ?_
    actual_mass := massB_eq_scaled_integral sol htau
    positive_finite_mass_unique := ?_
    small_mass := ?_
    gaussian_at_zero := ?_
    mass_at_zero := ?_ }
  · intro other x
    exact planar_solution_unique htau (sol.toPlanar htau) other x
  · exact ⟨sol.initial_z,sol.initial_w,
      (sol.equation_z.derivative 0 (by norm_num : (0:ℝ)≥0)).deriv.trans sol.initial_dz,
      (sol.equation_w.derivative 0 (by norm_num : (0:ℝ)≥0)).deriv.trans sol.initial_dw⟩
  · intro R hR eps heps
    exact planar_C2_parameter_continuity htau hR heps
  · intro sigma hsigma hpos hfinite heq
    exact positive_finite_massB_injective sol (globalSolution sigma hsigma) htau hsigma hpos hfinite heq
  · intro hpos hB
    have ht : 0 < tau := by
      by_contra hn
      have hz : tau=0 := by linarith
      subst tau
      rw [massB_zero] at hpos
      exact (lt_irrefl _) hpos
    exact ⟨sol.companion_mass_infinite ht hB,sol.small_mass_log_integrable ht hB⟩
  · intro hz
    subst tau
    exact solution_zero sol
  · intro hz
    subst tau
    exact massB_zero sol

end EndpointRadial

#print axioms EndpointRadial.massB_eq_scaled_integral
#print axioms EndpointRadial.manuscript_endpoint_radial_ivp

