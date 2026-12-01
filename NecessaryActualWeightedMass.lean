import NecessaryActualTightness
import NecessaryRelativeWeights
import NecessaryWeightedMass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.LocalDefects.PositiveLocalSequence
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {D : PlanarPDE.Domain}

theorem weighted_source_total_integrals (s : PositiveLocalSequence D) (n : ℕ) :
    (∫ x, (1+s.V n x/s.p n)*sourceU s n x) =
      (∫ x in ball (0 : E) (s.radius n), (1+s.V n x/s.p n)*s.f n x) ∧
    (∫ x, (1+s.U n x/s.q n)*sourceV s n x) =
      (∫ x in ball (0 : E) (s.radius n), (1+s.U n x/s.q n)*s.g n x) := by
  have heu : (fun x => (1+s.V n x/s.p n)*sourceU s n x) =
      (ball (0 : E) (s.radius n)).indicator (fun x => (1+s.V n x/s.p n)*s.f n x) := by
    funext x
    by_cases hx : x∈ball (0 : E) (s.radius n)
    · simp only [sourceU,indicator_of_mem hx]
    · simp only [sourceU,indicator_of_notMem hx,mul_zero]
  have hev : (fun x => (1+s.U n x/s.q n)*sourceV s n x) =
      (ball (0 : E) (s.radius n)).indicator (fun x => (1+s.U n x/s.q n)*s.g n x) := by
    funext x
    by_cases hx : x∈ball (0 : E) (s.radius n)
    · simp only [sourceV,indicator_of_mem hx]
    · simp only [sourceV,indicator_of_notMem hx,mul_zero]
  rw [heu,hev,integral_indicator measurableSet_ball,integral_indicator measurableSet_ball]
  exact ⟨rfl,rfl⟩

theorem actual_weighted_mass_limits (s : PositiveLocalSequence D)
    {U V : E → ℝ} (hU : Continuous U) (hV : Continuous V)
    (hu : ∀ K : ℝ, TendstoUniformlyOn s.U U atTop (closedBall (0 : E) K))
    (hv : ∀ K : ℝ, TendstoUniformlyOn s.V V atTop (closedBall (0 : E) K))
    (ht : s.OrdinaryTightness) {C : ℝ}
    (hheight : ∀ n x, x∈ball (s.ξ n) s.ρ →
      (s.solution n).u x/s.A n+(s.solution n).v x/s.B n ≤ C) :
    Tendsto (fun n => ∫ x in ball (0 : E) (s.radius n),
      (1+s.V n x/s.p n)*s.f n x) atTop (𝓝 (∫ x, Real.exp (V x))) ∧
    Tendsto (fun n => ∫ x in ball (0 : E) (s.radius n),
      (1+s.U n x/s.q n)*s.g n x) atTop (𝓝 (∫ x, Real.exp (U x))) := by
  obtain ⟨_,_,hmU,hmV⟩ := s.actual_mass_limits_of_tightness hU hV hu hv ht
  have hπ : 2*Real.pi ≠ 0 := by positivity
  have hmu : Tendsto (fun n => ∫ x, sourceU s n x) atTop (𝓝 (∫ x, Real.exp (V x))) := by
    have hm := hmU.mul_const (2*Real.pi)
    simp only [massU,div_mul_cancel₀ _ hπ] at hm
    apply hm.congr
    intro n
    exact (s.source_total_integrals n).1.symm
  have hmv : Tendsto (fun n => ∫ x, sourceV s n x) atTop (𝓝 (∫ x, Real.exp (U x))) := by
    have hm := hmV.mul_const (2*Real.pi)
    simp only [massV,div_mul_cancel₀ _ hπ] at hm
    apply hm.congr
    intro n
    exact (s.source_total_integrals n).2.symm
  have hws := s.relative_height_bounds_weights hheight
  have hloc := s.actual_relative_weights_uniform hU hV hu hv
  have htail := s.ordinary_tightness_components ht
  have hwu := weighted_mass_of_tightness s.sourceU (fun n x => 1+s.V n x/s.p n)
    (∫ x, Real.exp (V x)) (max C 0) (le_max_right _ _)
    (fun n => (s.truncated_sources_integrable n).1)
    (fun n => (s.truncated_sources_nonneg n).1)
    (fun n => (s.relative_weighted_sources_integrable n).1)
    (fun n x hx => ⟨(hws.1 n x hx).1,(hws.1 n x hx).2.trans (le_max_left _ _)⟩)
    hmu (by
      intro ε hε
      obtain ⟨K,hK,he⟩ := htail ε hε
      exact ⟨K,by linarith,he.mono (fun _ hn => hn.1)⟩) (by
      intro K _ ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hloc K).1 ε hε] with n hn
      intro x hx
      simpa only [Real.dist_eq,abs_sub_comm] using hn x hx)
  have hwv := weighted_mass_of_tightness s.sourceV (fun n x => 1+s.U n x/s.q n)
    (∫ x, Real.exp (U x)) (max C 0) (le_max_right _ _)
    (fun n => (s.truncated_sources_integrable n).2)
    (fun n => (s.truncated_sources_nonneg n).2)
    (fun n => (s.relative_weighted_sources_integrable n).2)
    (fun n x hx => ⟨(hws.2 n x hx).1,(hws.2 n x hx).2.trans (le_max_left _ _)⟩)
    hmv (by
      intro ε hε
      obtain ⟨K,hK,he⟩ := htail ε hε
      exact ⟨K,by linarith,he.mono (fun _ hn => hn.2)⟩) (by
      intro K _ ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hloc K).2 ε hε] with n hn
      intro x hx
      simpa only [Real.dist_eq,abs_sub_comm] using hn x hx)
  exact ⟨hwu.congr (fun n => (s.weighted_source_total_integrals n).1),
    hwv.congr (fun n => (s.weighted_source_total_integrals n).2)⟩

end RadialPower.LocalDefects.PositiveLocalSequence
