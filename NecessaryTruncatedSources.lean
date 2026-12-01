import NecessaryLocalSequence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.LocalDefects.PositiveLocalSequence
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {D : PlanarPDE.Domain}

def sourceU (s : PositiveLocalSequence D) (n : ℕ) : E → ℝ :=
  (ball (0 : E) (s.radius n)).indicator (s.f n)
def sourceV (s : PositiveLocalSequence D) (n : ℕ) : E → ℝ :=
  (ball (0 : E) (s.radius n)).indicator (s.g n)

theorem sources_continuous (s : PositiveLocalSequence D) (n : ℕ) :
    ContinuousOn (s.f n) (closedBall (0 : E) (s.radius n)) ∧
    ContinuousOn (s.g n) (closedBall (0 : E) (s.radius n)) := by
  let S := (fun y : E => s.ξ n+s.δ n • y) ⁻¹' D.region
  obtain ⟨_,hi,hU,hV,_⟩ := actual_local_normalized_system (s.solution n)
    (s.p_pos n) (s.q_pos n) s.ρ_pos (s.δ_pos n) (s.A_pos n) (s.B_pos n)
    (s.local_interior n) (s.balance_u n) (s.balance_v n)
  have hu : ContinuousOn (s.U n) S := hU.continuousOn
  have hv : ContinuousOn (s.V n) S := hV.continuousOn
  have hf : ContinuousOn (s.f n) S :=
    (continuousOn_const.add (hv.div_const (s.p n))).rpow_const
      (fun _ _ => Or.inr (s.p_pos n).le)
  have hg : ContinuousOn (s.g n) S :=
    (continuousOn_const.add (hu.div_const (s.q n))).rpow_const
      (fun _ _ => Or.inr (s.q_pos n).le)
  exact ⟨hf.mono hi,hg.mono hi⟩

theorem truncated_sources_measurable (s : PositiveLocalSequence D) (n : ℕ) :
    Measurable (s.sourceU n) ∧ Measurable (s.sourceV n) := by
  classical
  obtain ⟨hf,hg⟩ := s.sources_continuous n
  constructor
  · exact (hf.mono ball_subset_closedBall).measurable_piecewise
      continuousOn_const measurableSet_ball
  · exact (hg.mono ball_subset_closedBall).measurable_piecewise
      continuousOn_const measurableSet_ball

theorem sourceU_eq (s : PositiveLocalSequence D) (n : ℕ) {x : E}
    (hx : x∈ball (0 : E) (s.radius n)) : s.sourceU n x=s.f n x :=
  indicator_of_mem hx (s.f n)

theorem sourceV_eq (s : PositiveLocalSequence D) (n : ℕ) {x : E}
    (hx : x∈ball (0 : E) (s.radius n)) : s.sourceV n x=s.g n x :=
  indicator_of_mem hx (s.g n)

theorem truncated_sources_nonneg (s : PositiveLocalSequence D) (n : ℕ) :
    (∀ x, (0 : ℝ) ≤ sourceU s n x) ∧ (∀ x, (0 : ℝ) ≤ sourceV s n x) := by
  constructor
  · intro x
    by_cases hx : x∈ball (0 : E) (s.radius n)
    · rw [s.sourceU_eq n hx]
      exact Real.rpow_nonneg (s.actual_normalized_pde n x (ball_subset_closedBall hx)).2.1.le _
    · simp only [sourceU,indicator_of_notMem hx]
      rfl
  · intro x
    by_cases hx : x∈ball (0 : E) (s.radius n)
    · rw [s.sourceV_eq n hx]
      exact Real.rpow_nonneg (s.actual_normalized_pde n x (ball_subset_closedBall hx)).1.le _
    · simp only [sourceV,indicator_of_notMem hx]
      rfl

theorem truncated_sources_integrable (s : PositiveLocalSequence D) (n : ℕ) :
    Integrable (s.sourceU n) ∧ Integrable (s.sourceV n) := by
  obtain ⟨hf,_,hg,_,_,_⟩ := s.local_integrals_finite n
  exact ⟨hf.integrable_indicator measurableSet_ball,hg.integrable_indicator measurableSet_ball⟩

theorem absolute_log_sources_integrable (s : PositiveLocalSequence D) (n : ℕ) :
    IntegrableOn (fun x => |Real.log ‖x‖| * s.sourceU n x) (ball (0 : E) (s.radius n)) ∧
    IntegrableOn (fun x => |Real.log ‖x‖| * s.sourceV n x) (ball (0 : E) (s.radius n)) := by
  obtain ⟨_,hf,_,hg,_,_⟩ := s.local_integrals_finite n
  constructor
  · apply IntegrableOn.congr_fun hf.norm _ measurableSet_ball
    intro x hx
    dsimp only
    have hn : 0 ≤ s.f n x := Real.rpow_nonneg
      (s.actual_normalized_pde n x (ball_subset_closedBall hx)).2.1.le (s.p n)
    rw [s.sourceU_eq n hx,Real.norm_eq_abs,abs_mul,abs_of_nonneg hn]
  · apply IntegrableOn.congr_fun hg.norm _ measurableSet_ball
    intro x hx
    dsimp only
    have hn : 0 ≤ s.g n x := Real.rpow_nonneg
      (s.actual_normalized_pde n x (ball_subset_closedBall hx)).1.le (s.q n)
    rw [s.sourceV_eq n hx,Real.norm_eq_abs,abs_mul,abs_of_nonneg hn]

end RadialPower.LocalDefects.PositiveLocalSequence
