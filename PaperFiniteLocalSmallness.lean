import PaperOrderedSmallness
import PaperSourceCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration

theorem finite_nonatom_small_ball {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : FiniteMeasure X)
    (a : X) (ha : (μ : Measure X) {a}=0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ (μ : Measure X) (closedBall a r) < ENNReal.ofReal ε := by
  have hinter : (⋂ r > (0:ℝ), closedBall a r) = {a} := by
    ext y
    simp only [mem_iInter,mem_closedBall,mem_singleton_iff]
    constructor
    · intro hy
      exact dist_le_zero.mp (le_of_forall_pos_le_add (fun r hr => by simpa using hy r hr))
    · rintro rfl r hr
      simpa using hr.le
  have ht := tendsto_measure_biInter_gt (μ := (μ : Measure X))
    (s := fun r : ℝ => closedBall a r) (a := 0)
    (fun _ _ => isClosed_closedBall.measurableSet.nullMeasurableSet)
    (fun _ _ _ hij => closedBall_subset_closedBall hij)
    ⟨1,by norm_num,measure_ne_top _ _⟩
  rw [hinter,ha] at ht
  have hev := ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨r,hm,hr⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨r,hr,hm⟩

theorem finite_weak_closed_eventually_small {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μn : ℕ → FiniteMeasure X} {μ : FiniteMeasure X}
    (hw : Tendsto μn atTop (𝓝 μ)) {F : Set X} (hF : IsClosed F)
    {ε : ℝ} (hε : 0 ≤ ε) (hsmall : (μ : Measure X) F < ENNReal.ofReal ε) :
    ∀ᶠ n in atTop, (μn n : Measure X).real F ≤ ε := by
  have hs := FiniteMeasure.limsup_measure_closed_le_of_tendsto hw hF
  have he := eventually_lt_of_limsup_lt (hs.trans_lt hsmall)
  exact he.mono fun _ hn => (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn.le).trans_eq
    (ENNReal.toReal_ofReal hε)

theorem scaled_domain_power_real_closedBall (D : Domain) {w : PlanarPDE.Plane → ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀ x ∈ D.region, 0 < w x)
    {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (a : closure D.region) (r : ℝ) :
    ((Real.toNNReal t • domainPowerClosureFinite D w hw b hb : FiniteMeasure (closure D.region)) :
      Measure (closure D.region)).real (closedBall a r) =
        t*(∫ x in D.region∩closedBall (a : PlanarPDE.Plane) r, (w x)^b) := by
  change (((Real.toNNReal t • domainPowerClosureFinite D w hw b hb) (closedBall a r)) : ℝ)=_
  rw [FiniteMeasure.smul_apply,smul_eq_mul,NNReal.coe_mul,Real.coe_toNNReal _ ht]
  change t*(domainPowerClosureFinite D w hw b hb : Measure (closure D.region)).real (closedBall a r)=_
  rw [domainPowerClosureFinite_real_apply D hw hpos hb isClosed_closedBall.measurableSet]
  have heq : (Subtype.val '' closedBall a r)∩D.region =
      D.region∩closedBall (a : PlanarPDE.Plane) r := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hx⟩
      exact ⟨hx,hy⟩
    · rintro ⟨hx,hy⟩
      exact ⟨⟨⟨x,subset_closure hx⟩,hy,rfl⟩,hx⟩
  rw [heq]

/-- At every point with no atom in either energy limit, both actual solution
components are uniformly O(1/min(p,q)) in a whole relative neighborhood. -/
theorem local_smallness_of_energy_nonatoms (D : Domain) (p q : ℕ → ℝ)
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    {B : ℝ} (hB : ∀ n, P (p n) (q n)*solutionEnergy (Z n) ≤ B)
    {μ ν : FiniteMeasure (closure D.region)}
    (hμ : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 μ))
    (hν : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).u (Z n).continuous_u (q n+1) (by linarith [hq n]))
      atTop (𝓝 ν))
    (a : closure D.region) (hμa : (μ : Measure (closure D.region)) {a}=0)
    (hνa : (ν : Measure (closure D.region)) {a}=0) :
    ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n in atTop, ∀ x ∈ D.region∩ball (a : PlanarPDE.Plane) r,
        (Z n).u x+(Z n).v x ≤ K/min (p n) (q n) := by
  obtain ⟨ε,hε,hlocal⟩ := Regularity.local_smallness_all_paths D
  obtain ⟨r₁,hr₁,hm₁⟩ := finite_nonatom_small_ball μ a hμa hε
  obtain ⟨r₂,hr₂,hm₂⟩ := finite_nonatom_small_ball ν a hνa hε
  let r := min r₁ r₂/4
  have hr : 0 < r := div_pos (lt_min hr₁ hr₂) (by norm_num)
  have hrle₁ : 4*r ≤ r₁ := by dsimp [r]; linarith [min_le_left r₁ r₂]
  have hrle₂ : 4*r ≤ r₂ := by dsimp [r]; linarith [min_le_right r₁ r₂]
  have hm := finite_weak_closed_eventually_small hμ isClosed_closedBall hε.le
    ((measure_mono (closedBall_subset_closedBall hrle₁)).trans_lt hm₁)
  have hn := finite_weak_closed_eventually_small hν isClosed_closedBall hε.le
    ((measure_mono (closedBall_subset_closedBall hrle₂)).trans_lt hm₂)
  obtain ⟨K,hK,hsmall⟩ := hlocal B r hr
  refine ⟨r,hr,K,hK,hsmall p q hpt hqt Z hB a ?_⟩
  filter_upwards [hm,hn] with n hm hn
  have hp1 : 0 < p n+1 := by linarith [hp n]
  have hq1 : 0 < q n+1 := by linarith [hq n]
  have hP : 0 ≤ P (p n) (q n) := by have := hp n; have := hq n; unfold P; positivity
  rw [scaled_domain_power_real_closedBall D (Z n).continuous_v (Z n).positive_v hp1 hP] at hm
  rw [scaled_domain_power_real_closedBall D (Z n).continuous_u (Z n).positive_u hq1 hP] at hn
  have hmono (w : PlanarPDE.Plane → ℝ) (hw : ContinuousOn w (closure D.region))
      (hwpos : ∀ x ∈ D.region, 0 < w x) {b : ℝ} (hb : 0 < b) :
      (∫ x in D.region∩ball (a : PlanarPDE.Plane) (4*r), (w x)^b) ≤
        ∫ x in D.region∩closedBall (a : PlanarPDE.Plane) (4*r), (w x)^b := by
    apply setIntegral_mono_set ((domain_positive_power_integrable D hw hb).mono_set inter_subset_left)
    · filter_upwards [ae_restrict_mem (D.isOpen.measurableSet.inter isClosed_closedBall.measurableSet)] with x hx
      exact Real.rpow_nonneg (hwpos x hx.1).le _
    · exact .of_forall (inter_subset_inter_right _ ball_subset_closedBall)
  exact ⟨(mul_le_mul_of_nonneg_left (hmono _ (Z n).continuous_v (Z n).positive_v hp1) hP).trans hm,
    (mul_le_mul_of_nonneg_left (hmono _ (Z n).continuous_u (Z n).positive_u hq1) hP).trans hn⟩

end PlanarArxiv.Concentration
