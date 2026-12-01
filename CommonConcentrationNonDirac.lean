import CommonConcentrationProbabilityCompact

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.CommonConcentration

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem probability_eq_dirac_of_singleton_one (μ : ProbabilityMeasure X) (x : X)
    (hx : (μ : Measure X) {x} = 1) : μ = diracProba x := by
  have hc : (μ : Measure X) {x}ᶜ = 0 := by
    rw [measure_compl (measurableSet_singleton x) (measure_ne_top _ _),measure_univ,hx]
    simp
  have hr := Measure.restrict_eq_self_of_ae_mem
    (show ∀ᵐ y ∂(μ : Measure X), y ∈ ({x} : Set X) from ae_iff.mpr hc)
  rw [Measure.restrict_singleton,hx,one_smul] at hr
  exact ProbabilityMeasure.toMeasure_injective hr.symm

/-- A non-Dirac probability has a strictly subunit closed neighborhood at
every point. Continuity of measure from above is proved on actual balls. -/
theorem nondirac_closed_ball_lt_one (μ : ProbabilityMeasure X)
    (hμ : ∀ x : X, μ ≠ diracProba x) (x : X) :
    ∃ r : ℝ, 0 < r ∧ (μ : Measure X) (closedBall x (2*r)) < 1 := by
  have hx : (μ : Measure X) {x} < 1 := lt_of_le_of_ne prob_le_one
    (fun h => hμ x (probability_eq_dirac_of_singleton_one μ x h))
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
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, (μ : Measure X) (closedBall x r) < 1 :=
    ht.eventually (gt_mem_nhds hx)
  obtain ⟨r,hbound,hr⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨r/2,half_pos hr,?_⟩
  have heq : 2*(r/2)=r := by ring
  rwa [heq]

/-- Portmanteau on one closed ball gives a genuine eventual subunit bound
with a real constant. -/
theorem weak_closed_ball_eventually_subunit
    {μn : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hweak : Tendsto μn atTop (𝓝 μ)) (x : X) (r : ℝ)
    (hball : (μ : Measure X) (closedBall x r) < 1) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ᶠ n in atTop,
      (μn n : Measure X).real (closedBall x r) ≤ α := by
  let m : ℝ := (μ : Measure X).real (closedBall x r)
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hm1 : m < 1 := by
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hball
    simpa only [m,measureReal_def,ENNReal.toReal_one] using h
  let α : ℝ := (m+1)/2
  have hα : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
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

/-- If the weak limit is not a Dirac mass, finitely many small balls cover
the compact space and all corresponding doubled balls have a common
eventual mass bound strictly below one. -/
theorem nondirac_finite_ball_cover [CompactSpace X] [Nonempty X]
    {μn : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hweak : Tendsto μn atTop (𝓝 μ)) (hμ : ∀ x : X, μ ≠ diracProba x) :
    ∃ F : Finset X, F.Nonempty ∧ ∃ ρ : X → ℝ,
      (∀ x, 0 < ρ x) ∧ (∀ y : X, ∃ x ∈ F, y ∈ ball x (ρ x)) ∧
      ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ᶠ n in atTop, ∀ x ∈ F,
        (μn n : Measure X).real (closedBall x (2*ρ x)) ≤ α := by
  classical
  choose ρ hρ hmass using nondirac_closed_ball_lt_one μ hμ
  choose α hα hα1 he using fun x => weak_closed_ball_eventually_subunit hweak x (2*ρ x) (hmass x)
  obtain ⟨F,hcover⟩ := isCompact_univ.elim_finite_subcover (fun x => ball x (ρ x))
    (fun _ => isOpen_ball) (by
      intro x _
      exact mem_iUnion.mpr ⟨x,mem_ball_self (hρ x)⟩)
  have hF : F.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hcover (mem_univ x))
    obtain ⟨hyF,_⟩ := mem_iUnion.mp hy
    exact ⟨y,hyF⟩
  let a : ℝ := F.sup' hF α
  have ha : 0 < a := by
    obtain ⟨x,hx⟩ := hF
    exact (hα x).trans_le (Finset.le_sup' α hx)
  have ha1 : a < 1 := (Finset.sup'_lt_iff hF).mpr fun x _ => hα1 x
  refine ⟨F,hF,ρ,hρ,?_,a,ha,ha1,?_⟩
  · intro y
    simpa only [mem_iUnion,exists_prop] using hcover (mem_univ y)
  · have hev : ∀ᶠ n in atTop, ∀ x ∈ F,
        (μn n : Measure X).real (closedBall x (2*ρ x)) ≤ α x :=
      (eventually_all_finite F.finite_toSet).mpr fun x _ => he x
    exact hev.mono fun n hn x hx => (hn x hx).trans (Finset.le_sup' α hx)

end PlanarPDE.CommonConcentration
