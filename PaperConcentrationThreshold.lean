import CommonConcentrationNonDirac
import Mathlib.MeasureTheory.Measure.Support
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
theorem subthreshold_closed_ball (μ : ProbabilityMeasure X)
    (x : X) {t : ℝ} (_ht : 0 < t)
    (hx : (μ : Measure X) {x} < ENNReal.ofReal t) :
    ∃ r : ℝ, 0 < r ∧ (μ : Measure X) (closedBall x (2*r)) < ENNReal.ofReal t := by
  have hinter : (⋂ r > (0:ℝ), closedBall x r) = {x} := by
    ext y
    simp only [mem_iInter,mem_closedBall,mem_singleton_iff]
    constructor
    · intro hy
      exact dist_le_zero.mp (le_of_forall_pos_le_add (fun r hr => by simpa using hy r hr))
    · rintro rfl r hr
      simpa using hr.le
  have ht := tendsto_measure_biInter_gt (μ := (μ : Measure X))
    (s := fun r : ℝ => closedBall x r) (a := 0)
    (fun _ _ => isClosed_closedBall.measurableSet.nullMeasurableSet)
    (fun _ _ _ hij => closedBall_subset_closedBall hij)
    ⟨1,by norm_num,measure_ne_top _ _⟩
  rw [hinter] at ht
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, (μ : Measure X) (closedBall x r) < ENNReal.ofReal t :=
    ht.eventually (gt_mem_nhds hx)
  obtain ⟨r,hbound,hr⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨r/2,half_pos hr,?_⟩
  have heq : 2*(r/2)=r := by ring
  rwa [heq]

/-- Portmanteau on one closed ball gives a genuine eventual subunit bound
with a real constant. -/
theorem weak_closed_ball_eventually_subthreshold
    {μn : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hweak : Tendsto μn atTop (𝓝 μ)) (x : X) (r : ℝ)
    {t : ℝ} (ht : 0 < t)
    (hball : (μ : Measure X) (closedBall x r) < ENNReal.ofReal t) :
    ∃ α : ℝ, 0 < α ∧ α < t ∧ ∀ᶠ n in atTop,
      (μn n : Measure X).real (closedBall x r) ≤ α := by
  let m : ℝ := (μ : Measure X).real (closedBall x r)
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hm1 : m < t := by
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hball
    simpa only [m,measureReal_def,ENNReal.toReal_ofReal ht.le] using h
  let α : ℝ := (m+t)/2
  have hα : 0 < α := by dsimp [α]; linarith
  have hα1 : α < t := by dsimp [α]; linarith
  have hmα : m < α := by dsimp [α]; linarith
  have hmass : (μ : Measure X) (closedBall x r) < ENNReal.ofReal α := by
    rw [←ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact (ENNReal.ofReal_lt_ofReal_iff hα).mpr hmα
  have hs := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hweak
    (F := closedBall x r) isClosed_closedBall
  have he := eventually_lt_of_limsup_lt (hs.trans_lt hmass)
  refine ⟨α,hα,hα1,he.mono fun n hn => ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn.le).trans_eq
    (ENNReal.toReal_ofReal hα.le)


end PlanarArxiv.Concentration
