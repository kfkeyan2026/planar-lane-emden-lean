import ReversePohozaevFiniteMass
import ReversePohozaevPhysicalMass
import NecessaryActualLimitBridges

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.ReversePohozaev
open RadialPower.LocalDefects
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The outer physical source limits and genuine local C2 convergence
produce a finite-mass entire PDE solution. No mass identity or tightness
is inserted as an assumption. -/
theorem physical_mass_limits_give_finite_entire_solution {D : PlanarPDE.Domain}
    (s : PositiveLocalSequence D) {U V : E → ℝ} {a b : ℝ}
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hu : ∀ K : ℝ, TendstoUniformlyOn s.U U atTop (closedBall (0 : E) K))
    (hv : ∀ K : ℝ, TendstoUniformlyOn s.V V atTop (closedBall (0 : E) K))
    (hu2 : ∀ x, Tendsto (fun n => iteratedFDeriv ℝ 2 (s.U n) x) atTop
      (𝓝 (iteratedFDeriv ℝ 2 U x)))
    (hv2 : ∀ x, Tendsto (fun n => iteratedFDeriv ℝ 2 (s.V n) x) atTop
      (𝓝 (iteratedFDeriv ℝ 2 V x)))
    (hmu : Tendsto (fun n => (s.q n/s.A n)*
      (∫ x in ball (s.ξ n) s.ρ, ((s.solution n).v x)^(s.p n))) atTop (𝓝 (2*Real.pi*a)))
    (hnu : Tendsto (fun n => (s.p n/s.B n)*
      (∫ x in ball (s.ξ n) s.ρ, ((s.solution n).u x)^(s.q n))) atTop (𝓝 (2*Real.pi*b))) :
    Integrable (fun x => Real.exp (V x)) ∧
      Integrable (fun x => Real.exp (U x)) ∧
      0 < (∫ x, Real.exp (V x))/(2*Real.pi) ∧
      0 < (∫ x, Real.exp (U x))/(2*Real.pi) ∧
      (∫ x, Real.exp (V x))/(2*Real.pi) ≤ a ∧
      (∫ x, Real.exp (U x))/(2*Real.pi) ≤ b ∧
      (∀ x, -Laplacian.laplacian U x = Real.exp (V x) ∧
        -Laplacian.laplacian V x = Real.exp (U x)) := by
  have htU : Tendsto (fun n => ∫ x, s.sourceU n x) atTop (𝓝 (2*Real.pi*a)) :=
    hmu.congr (fun n => (actual_sources_physical_integrals s n).1.symm)
  have htV : Tendsto (fun n => ∫ x, s.sourceV n x) atTop (𝓝 (2*Real.pi*b)) :=
    hnu.congr (fun n => (actual_sources_physical_integrals s n).2.symm)
  obtain ⟨hIV,hIU,hba,hbb⟩ := actual_entire_masses_finite s hU.continuous hV.continuous hu hv htU htV
  have hapos : 0 < (∫ x, Real.exp (V x))/(2*Real.pi) := by
    apply div_pos _ (by positivity : 0 < 2*Real.pi)
    exact integral_pos_of_integrable_nonneg_nonzero (Real.continuous_exp.comp hV.continuous)
      hIV (fun x => (Real.exp_pos (V x)).le) (Real.exp_ne_zero (V 0))
  have hbpos : 0 < (∫ x, Real.exp (U x))/(2*Real.pi) := by
    apply div_pos _ (by positivity : 0 < 2*Real.pi)
    exact integral_pos_of_integrable_nonneg_nonzero (Real.continuous_exp.comp hU.continuous)
      hIU (fun x => (Real.exp_pos (U x)).le) (Real.exp_ne_zero (U 0))
  refine ⟨hIV,hIU,hapos,hbpos,hba,hbb,?_⟩
  apply s.actual_entire_limit _ _ hu2 hv2
  · intro x
    exact (hu (‖x‖+1)).tendsto_at (by simp only [mem_closedBall,dist_zero_right]; linarith)
  · intro x
    exact (hv (‖x‖+1)).tendsto_at (by simp only [mem_closedBall,dist_zero_right]; linarith)

end RadialPower.ReversePohozaev
