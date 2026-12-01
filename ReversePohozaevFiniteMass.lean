import NecessaryActualSourceConvergence
import NecessaryActualTightness

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.ReversePohozaev
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Finite limiting total masses and actual local integral convergence
give integrability of the entire limit. No tightness is assumed here. -/
theorem integrable_of_local_and_total_mass_limits
    (f : ℕ → E → ℝ) (F : E → ℝ) {M : ℝ}
    (hfi : ∀ n, Integrable (f n)) (hfn : ∀ n x, 0 ≤ f n x)
    (hFc : Continuous F) (hFn : ∀ x, 0 ≤ F x)
    (hloc : ∀ K : ℝ, 0 < K → Tendsto
      (fun n => ∫ x in closedBall (0 : E) K, f n x) atTop
      (𝓝 (∫ x in closedBall (0 : E) K, F x)))
    (ht : Tendsto (fun n => ∫ x, f n x) atTop (𝓝 M)) :
    Integrable F ∧ (∫ x, F x) ≤ M := by
  have hball : ∀ K : ℝ, 0 < K → (∫ x in closedBall (0 : E) K, F x) ≤ M := by
    intro K hK
    exact le_of_tendsto_of_tendsto (hloc K hK) ht
      (Eventually.of_forall (fun n => setIntegral_le_integral (hfi n)
        (Eventually.of_forall (hfn n))))
  let r : ℕ → ℝ := fun n => (n : ℝ)+1
  have hr : Tendsto r atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hcover : AECover volume atTop (fun n => closedBall (0 : E) (r n)) :=
    aecover_closedBall hr
  have hI : Integrable F := by
    apply hcover.integrable_of_integral_bounded_of_nonneg_ae M
    · intro n
      exact hFc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    · exact Eventually.of_forall hFn
    · exact Eventually.of_forall (fun n => hball (r n) (by dsimp [r]; positivity))
  refine ⟨hI,?_⟩
  exact le_of_tendsto (hcover.integral_tendsto_of_countably_generated hI)
    (Eventually.of_forall (fun n => hball (r n) (by dsimp [r]; positivity)))

open RadialPower.LocalDefects

/-- The actual rescaled PDE sources have finite entire exponential limits
whenever their actual total integrals converge. -/
theorem actual_entire_masses_finite {D : PlanarPDE.Domain}
    (s : PositiveLocalSequence D) {U V : E → ℝ} {a b : ℝ}
    (hU : Continuous U) (hV : Continuous V)
    (hu : ∀ K : ℝ, TendstoUniformlyOn s.U U atTop (closedBall (0 : E) K))
    (hv : ∀ K : ℝ, TendstoUniformlyOn s.V V atTop (closedBall (0 : E) K))
    (hmu : Tendsto (fun n => ∫ x, s.sourceU n x) atTop (𝓝 (2*Real.pi*a)))
    (hnu : Tendsto (fun n => ∫ x, s.sourceV n x) atTop (𝓝 (2*Real.pi*b))) :
    Integrable (fun x => Real.exp (V x)) ∧
      Integrable (fun x => Real.exp (U x)) ∧
      (∫ x, Real.exp (V x))/(2*Real.pi) ≤ a ∧
      (∫ x, Real.exp (U x))/(2*Real.pi) ≤ b := by
  have hloc := s.actual_closed_ball_integral_limits hU hV hu hv
  have hIV := integrable_of_local_and_total_mass_limits s.sourceU (fun x => Real.exp (V x))
    (fun n => (s.truncated_sources_integrable n).1)
    (fun n => (s.truncated_sources_nonneg n).1) (Real.continuous_exp.comp hV)
    (fun x => (Real.exp_pos (V x)).le) (fun K _ => (hloc K).1) hmu
  have hIU := integrable_of_local_and_total_mass_limits s.sourceV (fun x => Real.exp (U x))
    (fun n => (s.truncated_sources_integrable n).2)
    (fun n => (s.truncated_sources_nonneg n).2) (Real.continuous_exp.comp hU)
    (fun x => (Real.exp_pos (U x)).le) (fun K _ => (hloc K).2) hnu
  refine ⟨hIV.1,hIU.1,?_,?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
    simpa only [mul_comm a] using hIV.2
  · apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
    simpa only [mul_comm b] using hIU.2

end RadialPower.ReversePohozaev
