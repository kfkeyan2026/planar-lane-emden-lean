import PaperSourceVanishing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual
open scoped Topology ENNReal BigOperators
namespace PlanarArxiv.Concentration

theorem scaled_source_limit_zero_ball (D : Domain)
    (w : ℕ → PlanarPDE.Plane → ℝ)
    (hw : ∀ n, ContinuousOn (w n) (closure D.region))
    (hwpos : ∀ n, ∀ x ∈ D.region, 0 < w n x)
    (b t m : ℕ → ℝ) (hb : ∀ n, 0 < b n) (ht : ∀ n, 0 ≤ t n)
    (hm : Tendsto m atTop atTop) (C : ℝ)
    {μ : FiniteMeasure (closure D.region)}
    (hweak : Tendsto (fun n => Real.toNNReal (t n) •
      domainPowerClosureFinite D (w n) (hw n) (b n) (hb n)) atTop (𝓝 μ))
    (a : closure D.region) (r : ℝ)
    (hbound : ∀ᶠ n in atTop, ∀ x ∈ D.region∩ball (a : PlanarPDE.Plane) r,
      t n*(w n x)^(b n) ≤ C/m n) :
    (μ : Measure (closure D.region)) (ball a r)=0 := by
  let A := D.region∩ball (a : PlanarPDE.Plane) r
  have hAm : MeasurableSet A := D.isOpen.measurableSet.inter measurableSet_ball
  have hAf : volume A < ∞ :=
    lt_of_le_of_lt (measure_mono (inter_subset_left.trans subset_closure)) D.compact.measure_lt_top
  let : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hAf⟩
  have hz : Tendsto (fun n => volume.real A*(C/m n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := volume.real A)).mul (hm.const_div_atTop C)
  apply finite_weak_open_null hweak isOpen_ball
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ hz
  filter_upwards [hbound] with n hn
  rw [scaled_domain_power_real_ball D (hw n) (hwpos n) (hb n) (ht n)]
  rw [← integral_const_mul]
  have hI := integral_mono_ae
    (((domain_positive_power_integrable D (hw n) (hb n)).mono_set inter_subset_left).const_mul (t n))
    (integrable_const (C/m n))
    ((ae_restrict_mem hAm).mono fun x hx => hn x hx)
  simpa only [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,A] using hI

theorem finite_atomic_of_support_subset {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : FiniteMeasure X) (F : Finset X)
    (hF : (μ : Measure X).support ⊆ (F : Set X)) :
    (μ : Measure X) = ∑ a ∈ F, ENNReal.ofReal ((μ : Measure X).real {a}) • Measure.dirac a := by
  classical
  have hae : ∀ᵐ x ∂(μ : Measure X), x ∈ F := by
    have h := (μ : Measure X).support_mem_ae
    change ∀ᵐ x ∂(μ : Measure X), x ∈ (μ : Measure X).support at h
    exact h.mono hF
  have h := Measure.ae_mem_finset_iff.mp hae
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using h

/-- Both source limits are supported on the common finite energy set.
No positivity or equality of atomic weights is assumed or concluded here. -/
theorem actual_source_limits_atomic (D : Domain) (p q : ℕ → ℝ)
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    {B : ℝ} (hB : ∀ n, P (p n) (q n)*solutionEnergy (Z n) ≤ B)
    (μ ν α β : FiniteMeasure (closure D.region))
    (hμ : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 μ))
    (hν : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).u (Z n).continuous_u (q n+1) (by linarith [hq n]))
      atTop (𝓝 ν))
    (hα : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n) (hp n)) atTop (𝓝 α))
    (hβ : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).u (Z n).continuous_u (q n) (hq n)) atTop (𝓝 β))
    (F : Finset (closure D.region))
    (hF : ∀ a ∉ F, (μ : Measure (closure D.region)) {a}=0 ∧
      (ν : Measure (closure D.region)) {a}=0) :
    (α : Measure (closure D.region)) =
        ∑ a ∈ F, ENNReal.ofReal ((α : Measure (closure D.region)).real {a}) • Measure.dirac a ∧
    (β : Measure (closure D.region)) =
        ∑ a ∈ F, ENNReal.ofReal ((β : Measure (closure D.region)).real {a}) • Measure.dirac a := by
  have hmt : Tendsto (fun n => min (p n) (q n)) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [hpt.eventually_ge_atTop b,hqt.eventually_ge_atTop b] with n hn hm
    exact le_min hn hm
  have hP (n : ℕ) : 0 ≤ P (p n) (q n) := by
    have := hp n
    have := hq n
    unfold P
    positivity
  have hout (a : closure D.region) (ha : a ∉ F) :
      a ∉ (α : Measure (closure D.region)).support ∧
      a ∉ (β : Measure (closure D.region)).support := by
    obtain ⟨r,hr,K,hK,hlocal⟩ := local_smallness_of_energy_nonatoms D p q hp hq hpt hqt Z hB
      hμ hν a (hF a ha).1 (hF a ha).2
    have hs := local_scaled_sources_bound D p q hpt hqt Z (ball (a : PlanarPDE.Plane) r) hK hlocal
    have hzα := scaled_source_limit_zero_ball D (fun n => (Z n).v)
      (fun n => (Z n).continuous_v) (fun n => (Z n).positive_v)
      p (fun n => P (p n) (q n)) (fun n => min (p n) (q n)) hp hP hmt (2*K^2)
      hα a r (hs.mono fun n hn x hx => (hn x hx).1)
    have hzβ := scaled_source_limit_zero_ball D (fun n => (Z n).u)
      (fun n => (Z n).continuous_u) (fun n => (Z n).positive_u)
      q (fun n => P (p n) (q n)) (fun n => min (p n) (q n)) hq hP hmt (2*K^2)
      hβ a r (hs.mono fun n hn x hx => (hn x hx).2)
    exact ⟨Measure.notMem_support_iff_exists.mpr ⟨ball a r,ball_mem_nhds a hr,hzα⟩,
      Measure.notMem_support_iff_exists.mpr ⟨ball a r,ball_mem_nhds a hr,hzβ⟩⟩
  constructor
  · apply finite_atomic_of_support_subset α F
    intro a ha
    by_contra hn
    exact (hout a hn).1 ha
  · apply finite_atomic_of_support_subset β F
    intro a ha
    by_contra hn
    exact (hout a hn).2 ha

end PlanarArxiv.Concentration
