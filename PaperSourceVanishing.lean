import PaperFiniteLocalSmallness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration

/-- A local O(1/min(p,q)) solution bound gives a uniform vanishing bound for
the actual scaled sources, even when the exponent ratio has no limit. -/
theorem local_scaled_sources_bound (D : Domain) (p q : ℕ → ℝ)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n)) (A : Set PlanarPDE.Plane)
    {K : ℝ} (hK : 0 < K)
    (hlocal : ∀ᶠ n in atTop, ∀ x ∈ D.region∩A,
      (Z n).u x+(Z n).v x ≤ K/min (p n) (q n)) :
    ∀ᶠ n in atTop, ∀ x ∈ D.region∩A,
      P (p n) (q n)*((Z n).v x)^(p n) ≤ 2*K^2/min (p n) (q n) ∧
      P (p n) (q n)*((Z n).u x)^(q n) ≤ 2*K^2/min (p n) (q n) := by
  filter_upwards [hlocal,hpt.eventually_ge_atTop 2,hqt.eventually_ge_atTop 2,
    hpt.eventually_ge_atTop K,hqt.eventually_ge_atTop K] with n hn hp hq hpK hqK x hx
  let m := min (p n) (q n)
  have hm : 0 < m := lt_min (by linarith) (by linarith)
  have hb : K/m ≤ 1 := (div_le_one hm).mpr (le_min hpK hqK)
  have hP : 0 ≤ P (p n) (q n) := by unfold P; positivity
  have hPm := harmonic_le_twice_minimum (show 0 < p n by linarith) (show 0 < q n by linarith)
  have hpow (w b : ℝ) (hw : 0 < w) (hwb : w ≤ K/m) (hbb : 2 ≤ b) :
      P (p n) (q n)*w^b ≤ 2*K^2/m := by
    have hw1 : w ≤ 1 := hwb.trans hb
    have hw2 : w^b ≤ (K/m)^2 := by
      calc
        _ ≤ w^(2:ℝ) := Real.rpow_le_rpow_of_exponent_ge hw hw1 hbb
        _ = w^2 := Real.rpow_two w
        _ ≤ (K/m)^2 := sq_le_sq₀ hw.le (by positivity) |>.mpr hwb
    calc
      _ ≤ P (p n) (q n)*(K/m)^2 := mul_le_mul_of_nonneg_left hw2 hP
      _ ≤ (2*m)*(K/m)^2 := mul_le_mul_of_nonneg_right hPm (sq_nonneg _)
      _ = 2*K^2/m := by field_simp
  have hu := (Z n).positive_u x hx.1
  have hv := (Z n).positive_v x hx.1
  exact ⟨hpow _ _ hv (by have := hn x hx; linarith) hp,
    hpow _ _ hu (by have := hn x hx; linarith) hq⟩

/-- A finite weak limit gives zero mass to an open set whenever its real
masses tend to zero. This avoids normalizing possibly zero source limits. -/
theorem finite_weak_open_null {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μn : ℕ → FiniteMeasure X} {μ : FiniteMeasure X}
    (hw : Tendsto μn atTop (𝓝 μ)) {G : Set X} (hG : IsOpen G)
    (hz : Tendsto (fun n => (μn n : Measure X).real G) atTop (𝓝 0)) :
    (μ : Measure X) G = 0 := by
  have ht : Tendsto (fun n => (μn n : Measure X).real univ) atTop
      (𝓝 ((μ : Measure X).real univ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hw.mass
  have hc : Tendsto (fun n => (μn n : Measure X).real Gᶜ) atTop
      (𝓝 ((μ : Measure X).real univ)) := by
    simpa only [measureReal_compl hG.measurableSet,sub_zero] using ht.sub hz
  have hc' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc
  simp only [Function.comp_def,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hc'
  have hs := FiniteMeasure.limsup_measure_closed_le_of_tendsto hw hG.isClosed_compl
  rw [hc'.limsup_eq] at hs
  have hrs := ENNReal.toReal_mono (measure_ne_top _ _) hs
  have hsum := measureReal_add_measureReal_compl (μ := (μ : Measure X)) hG.measurableSet
  have hzero : (μ : Measure X).real G=0 := by
    have hn : 0 ≤ (μ : Measure X).real G := measureReal_nonneg
    change (μ : Measure X).real univ ≤ (μ : Measure X).real Gᶜ at hrs
    linarith
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).mp
  simpa only [ENNReal.toReal_zero,measureReal_def] using hzero

theorem scaled_domain_power_real_ball (D : Domain) {w : PlanarPDE.Plane → ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀ x ∈ D.region, 0 < w x)
    {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (a : closure D.region) (r : ℝ) :
    ((Real.toNNReal t • domainPowerClosureFinite D w hw b hb : FiniteMeasure (closure D.region)) :
      Measure (closure D.region)).real (ball a r) =
        t*(∫ x in D.region∩ball (a : PlanarPDE.Plane) r, (w x)^b) := by
  change (((Real.toNNReal t • domainPowerClosureFinite D w hw b hb) (ball a r)) : ℝ)=_
  rw [FiniteMeasure.smul_apply,smul_eq_mul,NNReal.coe_mul,Real.coe_toNNReal _ ht]
  change t*(domainPowerClosureFinite D w hw b hb : Measure (closure D.region)).real (ball a r)=_
  rw [domainPowerClosureFinite_real_apply D hw hpos hb measurableSet_ball]
  have heq : (Subtype.val '' ball a r)∩D.region =
      D.region∩ball (a : PlanarPDE.Plane) r := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hx⟩
      exact ⟨hx,hy⟩
    · rintro ⟨hx,hy⟩
      exact ⟨⟨⟨x,subset_closure hx⟩,hy,rfl⟩,hx⟩
  rw [heq]

end PlanarArxiv.Concentration
