import PaperFiniteMeasureContinuitySet
import PaperSourceVanishing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration

/-- An isolating ball is a continuity set of a finite atomic measure and
has precisely the weight of its centre. -/
theorem finite_atomic_isolating_ball {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (F : Finset X) (c : X → ℝ) (μ : FiniteMeasure X)
    (hμ : (μ : Measure X)=∑ b ∈ F, ENNReal.ofReal (c b) • Measure.dirac b)
    {a : X} (ha : a ∈ F) (hc : 0 ≤ c a) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ b ∈ F, b ≠ a → r < dist b a) :
    (μ : Measure X) (frontier (ball a r))=0 ∧ (μ : Measure X).real (ball a r)=c a := by
  classical
  have hnot (b : X) (hb : b ∈ F) : b ∉ frontier (ball a r) := by
    intro hbf
    have he : dist b a=r := frontier_ball_subset_sphere hbf
    by_cases hba : b=a
    · subst b
      simp only [dist_self] at he
      linarith
    · linarith [hsep b hb hba]
  have hzero : (μ : Measure X) (frontier (ball a r))=0 := by
    rw [hμ,Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro b hb
    simp [Measure.smul_apply,hnot b hb]
  have hball : (μ : Measure X) (ball a r)=ENNReal.ofReal (c a) := by
    rw [hμ,Measure.finsetSum_apply]
    rw [Finset.sum_eq_single a]
    · simp [Measure.smul_apply,hr]
    · intro b hb hba
      have hn : b ∉ ball a r := not_lt_of_ge (hsep b hb hba).le
      simp [Measure.smul_apply,hn]
    · exact fun hn => False.elim (hn ha)
  exact ⟨hzero,by rw [measureReal_def,hball,ENNReal.toReal_ofReal hc]⟩

theorem finite_weak_atomic_ball_limit {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μn : ℕ → FiniteMeasure X} {μ : FiniteMeasure X} (hw : Tendsto μn atTop (𝓝 μ))
    (F : Finset X) (c : X → ℝ)
    (hμ : (μ : Measure X)=∑ b ∈ F, ENNReal.ofReal (c b) • Measure.dirac b)
    {a : X} (ha : a ∈ F) (hc : 0 ≤ c a) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ b ∈ F, b ≠ a → r < dist b a) :
    Tendsto (fun n => (μn n : Measure X).real (ball a r)) atTop (𝓝 (c a)) := by
  let : Nonempty X := ⟨a⟩
  obtain ⟨hz,he⟩ := finite_atomic_isolating_ball F c μ hμ ha hc hr hsep
  simpa only [he] using finite_weak_continuity_set hw hz

end PlanarArxiv.Concentration
