import PaperSourceMassBound
import PaperConcentrationMeasures
import CommonConcentrationProbabilityCompact

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual
open scoped Topology
namespace PlanarArxiv.Concentration

/-- Compactness for two bounded sequences of scaled probability measures,
including zero limiting masses. -/
theorem scaled_probability_pair_subsequence {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (μ ν : ℕ → ProbabilityMeasure X) (a b : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    {M : ℝ} (hM : ∀ᶠ n in atTop, a n ≤ M ∧ b n ≤ M) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ α β : FiniteMeasure X,
      Tendsto (fun n => Real.toNNReal (a (k n)) • (μ (k n)).toFiniteMeasure)
        atTop (𝓝 α) ∧
      Tendsto (fun n => Real.toNNReal (b (k n)) • (ν (k n)).toFiniteMeasure)
        atTop (𝓝 β) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hM
  let i := fun n : ℕ => n+N
  have hi : StrictMono i := fun _ _ h => Nat.add_lt_add_right h N
  have hmem (n : ℕ) : (a (i n),b (i n)) ∈ (Icc 0 M) ×ˢ (Icc 0 M) :=
    ⟨⟨ha _,(hN _ (Nat.le_add_left N n)).1⟩,
      ⟨hb _,(hN _ (Nat.le_add_left N n)).2⟩⟩
  obtain ⟨c,_,j,hj,hc⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hmem
  obtain ⟨u,l,hl,hu⟩ := compact_probability_subsequence (μ ∘ i ∘ j)
  obtain ⟨v,m,hm,hv⟩ := compact_probability_subsequence (ν ∘ i ∘ j ∘ l)
  have hc' := (hc.comp hl.tendsto_atTop).comp hm.tendsto_atTop
  have ha' := continuous_real_toNNReal.continuousAt.tendsto.comp
    (continuous_fst.continuousAt.tendsto.comp hc')
  have hb' := continuous_real_toNNReal.continuousAt.tendsto.comp
    (continuous_snd.continuousAt.tendsto.comp hc')
  have hu' := ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp
    (hu.comp hm.tendsto_atTop)
  have hv' := ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp hv
  exact ⟨i ∘ j ∘ l ∘ m,hi.comp (hj.comp (hl.comp hm)),
    Real.toNNReal c.1 • u.toFiniteMeasure,Real.toNNReal c.2 • v.toFiniteMeasure,
    ha'.smul hu',hb'.smul hv'⟩

theorem harmonic_le_twice_minimum {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    P p q ≤ 2*min p q := by
  unfold P
  apply (div_le_iff₀ (add_pos hp hq)).mpr
  rcases le_total p q with h|h
  · rw [min_eq_left h]
    nlinarith [sq_nonneg p]
  · rw [min_eq_right h]
    nlinarith [sq_nonneg q]

/-- The actual two scaled source measures admit a simultaneous weakly
convergent subsequence along every bounded-energy sequence. Positivity of
limiting atomic weights is deliberately not asserted at this stage. -/
theorem actual_source_pair_subsequence (D : Domain) (p q : ℕ → ℝ)
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    {B : ℝ} (hB : ∀ n, P (p n) (q n)*solutionEnergy (Z n) ≤ B) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ α β : FiniteMeasure (closure D.region),
      Tendsto (fun n => Real.toNNReal (P (p (k n)) (q (k n))) •
        domainPowerClosureFinite D (Z (k n)).v (Z (k n)).continuous_v
          (p (k n)) (hp (k n))) atTop (𝓝 α) ∧
      Tendsto (fun n => Real.toNNReal (P (p (k n)) (q (k n))) •
        domainPowerClosureFinite D (Z (k n)).u (Z (k n)).continuous_u
          (q (k n)) (hq (k n))) atTop (𝓝 β) := by
  let : CompactSpace (closure D.region) := isCompact_iff_compactSpace.mp D.compact
  let a := fun n => P (p n) (q n)*(∫ x in D.region, ((Z n).v x)^(p n))
  let b := fun n => P (p n) (q n)*(∫ x in D.region, ((Z n).u x)^(q n))
  have hP (n : ℕ) : 0 ≤ P (p n) (q n) := by
    have := hp n
    have := hq n
    unfold P
    positivity
  have ha (n : ℕ) : 0 ≤ a n := mul_nonneg (hP n)
    (domain_positive_power_integral_pos D (Z n).continuous_v (Z n).positive_v (hp n)).le
  have hb (n : ℕ) : 0 ≤ b n := mul_nonneg (hP n)
    (domain_positive_power_integral_pos D (Z n).continuous_u (Z n).positive_u (hq n)).le
  have hmass : ∀ᶠ n in atTop, a n ≤ 2*(max B 1+1) ∧ b n ≤ 2*(max B 1+1) := by
    filter_upwards [Regularity.source_mass_explicit_bound D p q hpt hqt Z hB] with n hn
    have hmin : 0 < min (p n) (q n) := lt_min (hp n) (hq n)
    have hbnd : P (p n) (q n)*((max B 1+1)/min (p n) (q n)) ≤ 2*(max B 1+1) := by
      calc
        _ ≤ (2*min (p n) (q n))*((max B 1+1)/min (p n) (q n)) :=
          mul_le_mul_of_nonneg_right (harmonic_le_twice_minimum (hp n) (hq n)) (by positivity)
        _ = _ := by field_simp
    exact ⟨(mul_le_mul_of_nonneg_left hn.1 (hP n)).trans hbnd,
      (mul_le_mul_of_nonneg_left hn.2 (hP n)).trans hbnd⟩
  let μ := fun n => domainPowerClosureProbability D (Z n).v (Z n).continuous_v
    (Z n).positive_v (p n) (hp n)
  let ν := fun n => domainPowerClosureProbability D (Z n).u (Z n).continuous_u
    (Z n).positive_u (q n) (hq n)
  obtain ⟨k,hk,α,β,hα,hβ⟩ := scaled_probability_pair_subsequence μ ν a b ha hb hmass
  refine ⟨k,hk,α,β,?_,?_⟩
  · convert hα using 1
    funext n
    rw [domainPowerClosureFinite_eq_mass_smul D (Z (k n)).continuous_v
      (Z (k n)).positive_v (hp (k n)),smul_smul,Real.toNNReal_mul (hP (k n))]
  · convert hβ using 1
    funext n
    rw [domainPowerClosureFinite_eq_mass_smul D (Z (k n)).continuous_u
      (Z (k n)).positive_u (hq (k n)),smul_smul,Real.toNNReal_mul (hP (k n))]

end PlanarArxiv.Concentration
