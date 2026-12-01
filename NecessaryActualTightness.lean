import NecessaryActualSourceConvergence
import NecessaryMassTightness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.LocalDefects.PositiveLocalSequence
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {D : PlanarPDE.Domain}

/-- The epsilon form of ordinary, unweighted annular mass tightness. -/
def OrdinaryTightness (s : PositiveLocalSequence D) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n in atTop,
    (∫ x in {x : E | K < ‖x‖ ∧ ‖x‖ < s.radius n}, s.f n x+s.g n x) ≤ ε

theorem source_total_integrals (s : PositiveLocalSequence D) (n : ℕ) :
    (∫ x, sourceU s n x) = (∫ x in ball (0 : E) (s.radius n), s.f n x) ∧
    (∫ x, sourceV s n x) = (∫ x in ball (0 : E) (s.radius n), s.g n x) :=
  ⟨integral_indicator measurableSet_ball,integral_indicator measurableSet_ball⟩

theorem source_tail_integrals (s : PositiveLocalSequence D) (n : ℕ) (K : ℝ) :
    (∫ x in (closedBall (0 : E) K)ᶜ, sourceU s n x) =
      (∫ x in {x : E | K < ‖x‖ ∧ ‖x‖ < s.radius n}, s.f n x) ∧
    (∫ x in (closedBall (0 : E) K)ᶜ, sourceV s n x) =
      (∫ x in {x : E | K < ‖x‖ ∧ ‖x‖ < s.radius n}, s.g n x) := by
  have hs : ball (0 : E) (s.radius n) ∩ (closedBall (0 : E) K)ᶜ =
      {x : E | K < ‖x‖ ∧ ‖x‖ < s.radius n} := by
    ext x
    simp only [mem_inter_iff,mem_ball,mem_compl_iff,mem_closedBall,
      dist_zero_right,not_le,mem_ofPred_eq]
    exact and_comm
  constructor
  · dsimp only [sourceU]
    rw [integral_indicator measurableSet_ball,Measure.restrict_restrict measurableSet_ball,hs]
  · dsimp only [sourceV]
    rw [integral_indicator measurableSet_ball,Measure.restrict_restrict measurableSet_ball,hs]

theorem ordinary_tightness_components (s : PositiveLocalSequence D)
    (ht : s.OrdinaryTightness) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n in atTop,
      (∫ x in (closedBall (0 : E) K)ᶜ, sourceU s n x) ≤ ε ∧
      (∫ x in (closedBall (0 : E) K)ᶜ, sourceV s n x) ≤ ε := by
  intro ε hε
  obtain ⟨K,hK,he⟩ := ht ε hε
  refine ⟨K,hK,he.mono ?_⟩
  intro n hn
  have hi : {x : E | K < ‖x‖ ∧ ‖x‖ < s.radius n} ⊆ ball (0 : E) (s.radius n) := by
    intro x hx
    simpa only [mem_ball,dist_zero_right] using hx.2
  obtain ⟨hf,_,hg,_,_,_⟩ := s.local_integrals_finite n
  have hsum := integral_add (hf.mono_set hi) (hg.mono_set hi)
  have hmeas : MeasurableSet {x : E | K < ‖x‖ ∧ ‖x‖ < s.radius n} :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hfu : 0 ≤ ∫ x in {x : E | K < ‖x‖ ∧ ‖x‖ < s.radius n}, s.f n x := by
    apply setIntegral_nonneg hmeas
    intro x hx
    exact Real.rpow_nonneg (s.actual_normalized_pde n x (ball_subset_closedBall (hi hx))).2.1.le _
  have hgv : 0 ≤ ∫ x in {x : E | K < ‖x‖ ∧ ‖x‖ < s.radius n}, s.g n x := by
    apply setIntegral_nonneg hmeas
    intro x hx
    exact Real.rpow_nonneg (s.actual_normalized_pde n x (ball_subset_closedBall (hi hx))).1.le _
  rw [(s.source_tail_integrals n K).1,(s.source_tail_integrals n K).2]
  constructor <;> linarith

theorem actual_mass_limits_of_tightness (s : PositiveLocalSequence D)
    {U V : E → ℝ} (hU : Continuous U) (hV : Continuous V)
    (hu : ∀ K : ℝ, TendstoUniformlyOn s.U U atTop (closedBall (0 : E) K))
    (hv : ∀ K : ℝ, TendstoUniformlyOn s.V V atTop (closedBall (0 : E) K))
    (ht : s.OrdinaryTightness) :
    Integrable (fun x => Real.exp (V x)) ∧ Integrable (fun x => Real.exp (U x)) ∧
    Tendsto s.massU atTop (𝓝 ((∫ x, Real.exp (V x))/(2*Real.pi))) ∧
    Tendsto s.massV atTop (𝓝 ((∫ x, Real.exp (U x))/(2*Real.pi))) := by
  have hloc := s.actual_closed_ball_integral_limits hU hV hu hv
  have htail := s.ordinary_tightness_components ht
  have hau := ordinary_tightness_mass_convergence s.sourceU (fun x => Real.exp (V x))
    (fun n => (s.truncated_sources_integrable n).1)
    (fun n => (s.truncated_sources_nonneg n).1)
    (Real.continuous_exp.comp hV) (fun x => (Real.exp_pos (V x)).le)
    (fun K _ => (hloc K).1) (by
      intro ε hε
      obtain ⟨K,hK,he⟩ := htail ε hε
      exact ⟨K,by linarith,he.mono (fun _ hn => hn.1)⟩)
  have hav := ordinary_tightness_mass_convergence s.sourceV (fun x => Real.exp (U x))
    (fun n => (s.truncated_sources_integrable n).2)
    (fun n => (s.truncated_sources_nonneg n).2)
    (Real.continuous_exp.comp hU) (fun x => (Real.exp_pos (U x)).le)
    (fun K _ => (hloc K).2) (by
      intro ε hε
      obtain ⟨K,hK,he⟩ := htail ε hε
      exact ⟨K,by linarith,he.mono (fun _ hn => hn.2)⟩)
  refine ⟨hau.1,hav.1,?_,?_⟩
  · apply (hau.2.1.div_const (2*Real.pi)).congr
    intro n
    rw [(s.source_total_integrals n).1]
    rfl
  · apply (hav.2.1.div_const (2*Real.pi)).congr
    intro n
    rw [(s.source_total_integrals n).2]
    rfl

end RadialPower.LocalDefects.PositiveLocalSequence
