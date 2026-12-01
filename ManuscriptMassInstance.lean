import AnalysisBridge
import PowerSourceLimit
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Filter MeasureTheory
open scoped Topology ENNReal
set_option autoImplicit false
namespace PlanarMass
abbrev Plane := EuclideanSpace ℝ (Fin 2)
/-- Lebesgue area divided by `2π`, as in the manuscript's core masses. -/
noncomputable def coreMeasure : Measure Plane := ENNReal.ofReal (1 / (2 * Real.pi)) • volume
instance : IsFiniteMeasureOnCompacts coreMeasure := by
  unfold coreMeasure
  exact IsFiniteMeasureOnCompacts.smul volume ENNReal.ofReal_ne_top
/-- Zero extension of the normalized positive-part source from its inner domain. -/
noncomputable def coreSource (p r : ℝ) (v : Plane → ℝ) : Plane → ℝ :=
  (Metric.ball 0 r).indicator (fun x => (max (1 + v x / p) 0) ^ p)
/-- Zero-order local uniform convergence. The manuscript's `C²_loc` convergence
includes this condition. Values outside the expanding domains do not affect it. -/
def CoreLocallyUniform (v : ℕ → Plane → ℝ) (vlim : Plane → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x ∈ Metric.closedBall (0 : Plane) R,
      |v n x - vlim x| < ε

lemma positive_part_power_le_exp {p z : ℝ} (hp : 0 < p) :
    (max (1 + z / p) 0) ^ p ≤ Real.exp z := by
  by_cases h : 0 < 1 + z / p
  · rw [max_eq_left h.le, Real.rpow_def_of_pos h]
    apply Real.exp_le_exp.mpr
    have hl := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos h) hp.le
    have he : ((1 + z / p) - 1) * p = z := by field_simp; ring
    simpa only [he] using hl
  · rw [max_eq_right (le_of_not_gt h), Real.zero_rpow hp.ne']
    exact (Real.exp_pos z).le

lemma coreSource_nonnegative (p r : ℝ) (v : Plane → ℝ) (x : Plane) :
    0 ≤ coreSource p r v x := by
  unfold coreSource
  by_cases hx : x ∈ Metric.ball (0 : Plane) r
  · simp only [Set.indicator_of_mem hx]
    exact Real.rpow_nonneg (le_max_right _ _) _
  · simp [hx]

lemma coreSource_integrable {p r : ℝ} {v : Plane → ℝ} (hp : 0 < p)
    (hv : ContinuousOn v (Metric.closedBall 0 r)) :
    Integrable (coreSource p r v) coreMeasure := by
  have hc : ContinuousOn (fun x => (max (1 + v x / p) 0) ^ p)
      (Metric.closedBall 0 r) := by
    exact ((continuousOn_const.add (hv.div_const p)).sup continuousOn_const).rpow_const
      (fun _ _ => Or.inr hp.le)
  have hi : IntegrableOn (fun x => (max (1 + v x / p) 0) ^ p)
      (Metric.ball 0 r) coreMeasure :=
    (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  exact hi.integrable_indicator Metric.isOpen_ball.measurableSet

lemma coreLocallyUniform_pointwise {v : ℕ → Plane → ℝ} {vlim : Plane → ℝ}
    (h : CoreLocallyUniform v vlim) (x : Plane) :
    Tendsto (fun n => v n x) atTop (𝓝 (vlim x)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := h ‖x‖ (norm_nonneg _) ε hε
  refine ⟨N, fun n hn => ?_⟩
  simpa only [Real.dist_eq] using hN n hn x (by simp [Metric.mem_closedBall])

lemma coreSource_pointwise_limit {p r : ℕ → ℝ} {v : ℕ → Plane → ℝ}
    {vlim : Plane → ℝ} (hp : Tendsto p atTop atTop)
    (hr : Tendsto r atTop atTop) (hv : CoreLocallyUniform v vlim) (x : Plane) :
    Tendsto (fun n => coreSource (p n) (r n) (v n) x)
      atTop (𝓝 (Real.exp (vlim x))) := by
  apply (varying_real_power_source_limit hp (coreLocallyUniform_pointwise hv x)).congr'
  filter_upwards [hr.eventually (eventually_gt_atTop ‖x‖)] with n hn
  simp [coreSource, Metric.mem_ball, hn]

/-- No local majorant is assumed: compactness and local uniform convergence produce one. -/
lemma coreSource_eventual_ball_bound {p r : ℕ → ℝ} {v : ℕ → Plane → ℝ}
    {vlim : Plane → ℝ} (hp : ∀ n, 0 < p n)
    (hv : CoreLocallyUniform v vlim) (hc : Continuous vlim)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ Metric.ball (0 : Plane) R,
      ‖coreSource (p n) (r n) (v n) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane) R).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨N, hN⟩ := hv R hR 1 (by norm_num)
  refine ⟨Real.exp (C + 1), eventually_atTop.2 ⟨N, ?_⟩⟩
  intro n hn x hx
  have hxc := Metric.ball_subset_closedBall hx
  have hvlim : vlim x ≤ C := le_trans (le_abs_self _) (hC x hxc)
  have hdiff : v n x - vlim x < 1 := lt_of_le_of_lt (le_abs_self _) (hN n hn x hxc)
  have hupper : v n x ≤ C + 1 := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (coreSource_nonnegative _ _ _ _)]
  unfold coreSource
  by_cases hxin : x ∈ Metric.ball (0 : Plane) (r n)
  · simp only [Set.indicator_of_mem hxin]
    exact (positive_part_power_le_exp (hp n)).trans (Real.exp_le_exp.mpr hupper)
  · simp only [Set.indicator_of_notMem hxin]
    exact (Real.exp_pos _).le

lemma normalized_core_ball_convergence {p r : ℕ → ℝ} {v : ℕ → Plane → ℝ}
    {vlim : Plane → ℝ} (hp : ∀ n, 0 < p n) (hpinf : Tendsto p atTop atTop)
    (hrinf : Tendsto r atTop atTop)
    (hvc : ∀ n, ContinuousOn (v n) (Metric.closedBall 0 (r n)))
    (hv : CoreLocallyUniform v vlim) (hc : Continuous vlim)
    (R : ℝ) (hR : 0 ≤ R) :
    SeqConverges (fun n => ∫ x in Metric.ball 0 R,
      coreSource (p n) (r n) (v n) x ∂coreMeasure)
      (∫ x in Metric.ball 0 R, Real.exp (vlim x) ∂coreMeasure) := by
  obtain ⟨C, hC⟩ := coreSource_eventual_ball_bound hp hv hc R hR
  apply seqConverges_of_tendsto
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · exact Filter.Eventually.of_forall
      (fun n => (coreSource_integrable (hp n) (hvc n)).aestronglyMeasurable.restrict)
  · filter_upwards [hC] with n hn
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact hn x hx
  · exact integrableOn_const (by finiteness)
  · exact Filter.Eventually.of_forall (coreSource_pointwise_limit hpinf hrinf hv)

#print axioms positive_part_power_le_exp
#print axioms coreSource_nonnegative
#print axioms coreLocallyUniform_pointwise
#print axioms coreSource_pointwise_limit
#print axioms coreSource_eventual_ball_bound
#print axioms coreSource_integrable
#print axioms normalized_core_ball_convergence

/-- The analytic data used by the manuscript's conditional criterion.
`Vn` is paired with exponent `p`; `Un` is paired with exponent `q`.
The domain radius is `rho/delta_n` in the paper. Its divergence is the only
property of the scale needed in this lemma. Smooth PDE solutions supply
`core_continuous_*`; `C²_loc` convergence supplies `local_*` and continuous limits.
No PDE equation, local source bound, source limit, or tightness is assumed here. -/
structure NormalizedCoreData where
  p : ℕ → ℝ
  q : ℕ → ℝ
  r : ℕ → ℝ
  Un : ℕ → Plane → ℝ
  Vn : ℕ → Plane → ℝ
  U : Plane → ℝ
  V : Plane → ℝ
  p_positive : ∀ n, 0 < p n
  q_positive : ∀ n, 0 < q n
  p_diverges : Tendsto p atTop atTop
  q_diverges : Tendsto q atTop atTop
  domain_expands : Tendsto r atTop atTop
  core_continuous_U : ∀ n, ContinuousOn (Un n) (Metric.closedBall 0 (r n))
  core_continuous_V : ∀ n, ContinuousOn (Vn n) (Metric.closedBall 0 (r n))
  local_U : CoreLocallyUniform Un U
  local_V : CoreLocallyUniform Vn V
  continuous_U : Continuous U
  continuous_V : Continuous V
  finite_mass_U : Integrable (fun x => Real.exp (U x)) coreMeasure
  finite_mass_V : Integrable (fun x => Real.exp (V x)) coreMeasure

namespace NormalizedCoreData
noncomputable def F (D : NormalizedCoreData) (n : ℕ) : Plane → ℝ :=
  coreSource (D.p n) (D.r n) (D.Vn n)
noncomputable def G (D : NormalizedCoreData) (n : ℕ) : Plane → ℝ :=
  coreSource (D.q n) (D.r n) (D.Un n)
noncomputable def a (D : NormalizedCoreData) : ℝ := ∫ x, Real.exp (D.V x) ∂coreMeasure
noncomputable def b (D : NormalizedCoreData) : ℝ := ∫ x, Real.exp (D.U x) ∂coreMeasure

/-- The conditional no-additional-mass criterion in its actual normalized planar
core setting. Local ball convergence and all domination are derived above. -/
theorem no_additional_mass_normalized (D : NormalizedCoreData) {A B : ℝ}
    (htF : Tendsto (fun n => ∫ x, D.F n x ∂coreMeasure) atTop (𝓝 A))
    (htG : Tendsto (fun n => ∫ x, D.G n x ∂coreMeasure) atTop (𝓝 B))
    (ha : 2 < D.a) (hb : 2 < D.b) (hab : D.a * D.b = 2 * (D.a + D.b))
    (hAB : A * B ≤ 2 * (A + B)) :
    A = D.a ∧ B = D.b ∧ ∀ ε : ℝ, 0 < ε →
      ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (∫ x in (Metric.ball 0 R)ᶜ, D.F n x ∂coreMeasure) +
        (∫ x in (Metric.ball 0 R)ᶜ, D.G n x ∂coreMeasure) < ε := by
  have hFi : ∀ n, Integrable (D.F n) coreMeasure :=
    fun n => coreSource_integrable (D.p_positive n) (D.core_continuous_V n)
  have hGi : ∀ n, Integrable (D.G n) coreMeasure :=
    fun n => coreSource_integrable (D.q_positive n) (D.core_continuous_U n)
  have hFn : ∀ n, ∀ᵐ x ∂coreMeasure, 0 ≤ D.F n x :=
    fun n => Filter.Eventually.of_forall (coreSource_nonnegative _ _ _)
  have hGn : ∀ n, ∀ᵐ x ∂coreMeasure, 0 ≤ D.G n x :=
    fun n => Filter.Eventually.of_forall (coreSource_nonnegative _ _ _)
  have hlF := normalized_core_ball_convergence D.p_positive D.p_diverges D.domain_expands
    D.core_continuous_V D.local_V D.continuous_V
  have hlG := normalized_core_ball_convergence D.q_positive D.q_diverges D.domain_expands
    D.core_continuous_U D.local_U D.continuous_U
  have hballF : ∀ n R, 0 ≤ R →
      0 ≤ (∫ x in Metric.ball 0 R, D.F n x ∂coreMeasure) ∧
      (∫ x in Metric.ball 0 R, D.F n x ∂coreMeasure) ≤ ∫ x, D.F n x ∂coreMeasure := by
    intro n R _
    exact ⟨setIntegral_nonneg_of_ae (hFn n), setIntegral_le_integral (hFi n) (hFn n)⟩
  have hballG : ∀ n R, 0 ≤ R →
      0 ≤ (∫ x in Metric.ball 0 R, D.G n x ∂coreMeasure) ∧
      (∫ x in Metric.ball 0 R, D.G n x ∂coreMeasure) ≤ ∫ x, D.G n x ∂coreMeasure := by
    intro n R _
    exact ⟨setIntegral_nonneg_of_ae (hGn n), setIntegral_le_integral (hGi n) (hGn n)⟩
  obtain ⟨hA, hB, htight⟩ := pohozaev_no_additional_mass_and_tightness
    ha hb hab hAB (seqConverges_of_tendsto htF) (seqConverges_of_tendsto htG)
    hlF hlG (integral_ball_exhaustion D.finite_mass_V)
    (integral_ball_exhaustion D.finite_mass_U) hballF hballG
  refine ⟨hA, hB, ?_⟩
  intro ε hε
  obtain ⟨R₀, hR₀, hR⟩ := htight ε hε
  refine ⟨R₀, hR₀, ?_⟩
  intro R hRlarge
  obtain ⟨N, hN⟩ := hR R hRlarge
  refine ⟨N, ?_⟩
  intro n hn
  rw [tail_integral_eq_mass_deficit (hFi n), tail_integral_eq_mass_deficit (hGi n)]
  exact (hN n hn).2.2

end NormalizedCoreData

lemma coreMeasure_integral (f : Plane → ℝ) :
    (∫ x, f x ∂coreMeasure) = (1 / (2 * Real.pi)) * ∫ x, f x := by
  simp [coreMeasure, integral_smul_measure, ENNReal.toReal_ofReal,
    Real.pi_pos.le]

lemma coreMeasure_setIntegral (f : Plane → ℝ) (s : Set Plane) :
    (∫ x in s, f x ∂coreMeasure) = (1 / (2 * Real.pi)) * ∫ x in s, f x := by
  simp [coreMeasure, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal,
    Real.pi_pos.le]

#print axioms NormalizedCoreData.no_additional_mass_normalized
#print axioms coreMeasure_integral
#print axioms coreMeasure_setIntegral


lemma coreSource_volume_integrable {p r : ℝ} {v : Plane → ℝ} (hp : 0 < p)
    (hv : ContinuousOn v (Metric.closedBall 0 r)) :
    Integrable (coreSource p r v) volume := by
  have hi := coreSource_integrable hp hv
  unfold coreMeasure at hi
  exact (integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top).mp hi

namespace NormalizedCoreData

/-- Exact source tightness on the manuscript's open inner annuli, with unnormalized
Lebesgue area. Positive bases identify the positive-part sources with its literal
`(1+Vn/p)^p`, `(1+Un/q)^q` notation. No sphere measure argument is required:
strict annuli are contained in the complements of the fixed open balls. -/
theorem manuscript_no_additional_mass (D : NormalizedCoreData) {A B : ℝ}
    (htF : Tendsto (fun n => ∫ x, D.F n x ∂coreMeasure) atTop (𝓝 A))
    (htG : Tendsto (fun n => ∫ x, D.G n x ∂coreMeasure) atTop (𝓝 B))
    (ha : 2 < D.a) (hb : 2 < D.b) (hab : D.a * D.b = 2 * (D.a + D.b))
    (hAB : A * B ≤ 2 * (A + B))
    (hbaseV : ∀ n x, x ∈ Metric.ball (0 : Plane) (D.r n) → 0 < 1 + D.Vn n x / D.p n)
    (hbaseU : ∀ n x, x ∈ Metric.ball (0 : Plane) (D.r n) → 0 < 1 + D.Un n x / D.q n) :
    A = D.a ∧ B = D.b ∧ ∀ ε : ℝ, 0 < ε →
      ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (∫ x in {x : Plane | R < ‖x‖ ∧ ‖x‖ < D.r n},
          ((1 + D.Vn n x / D.p n) ^ D.p n + (1 + D.Un n x / D.q n) ^ D.q n)) < ε := by
  obtain ⟨hA, hB, htight⟩ := D.no_additional_mass_normalized htF htG ha hb hab hAB
  refine ⟨hA, hB, ?_⟩
  intro ε hε
  have hconstant : 0 < 1 / (2 * Real.pi) := by positivity
  obtain ⟨R₀, hR₀, hR⟩ := htight (ε * (1 / (2 * Real.pi))) (mul_pos hε hconstant)
  refine ⟨R₀, hR₀, ?_⟩
  intro R hRlarge
  obtain ⟨N, hN⟩ := hR R hRlarge
  refine ⟨N, ?_⟩
  intro n hn
  have htail := hN n hn
  rw [coreMeasure_setIntegral, coreMeasure_setIntegral] at htail
  have hvolume : (∫ x in (Metric.ball (0 : Plane) R)ᶜ, D.F n x) +
      (∫ x in (Metric.ball (0 : Plane) R)ᶜ, D.G n x) < ε := by
    nlinarith
  have hFi : Integrable (D.F n) volume :=
    coreSource_volume_integrable (D.p_positive n) (D.core_continuous_V n)
  have hGi : Integrable (D.G n) volume :=
    coreSource_volume_integrable (D.q_positive n) (D.core_continuous_U n)
  let S : Set Plane := {x | R < ‖x‖ ∧ ‖x‖ < D.r n}
  have hSm : MeasurableSet S := by
    exact (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)
  have hSeq : (∫ x in S, ((1 + D.Vn n x / D.p n) ^ D.p n +
      (1 + D.Un n x / D.q n) ^ D.q n)) = ∫ x in S, (D.F n x + D.G n x) := by
    apply setIntegral_congr_fun hSm
    intro x hx
    have hin : x ∈ Metric.ball (0 : Plane) (D.r n) := by
      simpa [Metric.mem_ball] using hx.2
    simp only [F, G, coreSource, Set.indicator_of_mem hin,
      max_eq_left (hbaseV n x hin).le, max_eq_left (hbaseU n x hin).le]
  have hsub : S ⊆ (Metric.ball (0 : Plane) R)ᶜ := by
    intro x hx
    simpa [Metric.mem_ball, not_lt] using (le_of_lt hx.1)
  have hle : (∫ x in S, (D.F n x + D.G n x)) ≤
      ∫ x in (Metric.ball (0 : Plane) R)ᶜ, (D.F n x + D.G n x) := by
    apply setIntegral_mono_set (hFi.add hGi).integrableOn
    · exact Filter.Eventually.of_forall (fun x =>
        add_nonneg (coreSource_nonnegative _ _ _ _) (coreSource_nonnegative _ _ _ _))
    · exact Filter.Eventually.of_forall hsub
  change (∫ x in S, ((1 + D.Vn n x / D.p n) ^ D.p n +
    (1 + D.Un n x / D.q n) ^ D.q n)) < ε
  rw [hSeq]
  apply lt_of_le_of_lt hle
  rw [integral_add hFi.integrableOn hGi.integrableOn]
  exact hvolume

end NormalizedCoreData

#print axioms coreSource_volume_integrable
#print axioms NormalizedCoreData.manuscript_no_additional_mass


/-- The conventional local `C²` convergence condition, written with the sum of
zero-, first-, and second-derivative sup-norm errors on each fixed compact ball.
Differentiability itself is not needed by the criterion; only its zero-order
projection is used. On expanding domains these derivatives are tested eventually
inside every fixed ball, so arbitrary exterior extensions are irrelevant. -/
def CoreC2Locally (v : ℕ → Plane → ℝ) (vlim : Plane → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ x ∈ Metric.closedBall (0 : Plane) R,
      |v n x - vlim x| + ‖fderiv ℝ (v n) x - fderiv ℝ vlim x‖ +
        ‖fderiv ℝ (fderiv ℝ (v n)) x - fderiv ℝ (fderiv ℝ vlim) x‖ < ε

lemma coreLocallyUniform_of_C2 {v : ℕ → Plane → ℝ} {vlim : Plane → ℝ}
    (h : CoreC2Locally v vlim) : CoreLocallyUniform v vlim := by
  intro R hR ε hε
  obtain ⟨N, hN⟩ := h R hR ε hε
  refine ⟨N, ?_⟩
  intro n hn x hx
  have hnx := hN n hn x hx
  have h1 := norm_nonneg (fderiv ℝ (v n) x - fderiv ℝ vlim x)
  have h2 := norm_nonneg (fderiv ℝ (fderiv ℝ (v n)) x - fderiv ℝ (fderiv ℝ vlim) x)
  linarith

lemma inner_radius_diverges {δ : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hδpos : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ρ / δ n) atTop atTop := by
  have hz : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hδ, Filter.Eventually.of_forall hδpos⟩
  simpa only [div_eq_mul_inv, Pi.inv_apply] using hz.inv_tendsto_nhdsGT_zero.const_mul_atTop hρ

lemma core_total_eq_normalized_integral {p r : ℝ} {v : Plane → ℝ}
    (hbase : ∀ x ∈ Metric.ball (0 : Plane) r, 0 < 1 + v x / p) :
    (∫ x, coreSource p r v x ∂coreMeasure) =
      (1 / (2 * Real.pi)) * ∫ x in Metric.ball 0 r, (1 + v x / p) ^ p := by
  rw [coreMeasure_integral]
  congr 1
  rw [coreSource, integral_indicator Metric.isOpen_ball.measurableSet]
  apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
  intro x hx
  dsimp only
  rw [max_eq_left (hbase x hx).le]

/-- A constructor using the manuscript's local `C²` convergence and shrinking
physical scale, with no source convergence or majorant input. -/
noncomputable def normalizedCoreDataOfC2
    (p q δ : ℕ → ℝ) (ρ : ℝ) (Un Vn : ℕ → Plane → ℝ) (U V : Plane → ℝ)
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hpinf : Tendsto p atTop atTop) (hqinf : Tendsto q atTop atTop)
    (hρ : 0 < ρ) (hδpos : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (hUn : ∀ n, ContinuousOn (Un n) (Metric.closedBall 0 (ρ / δ n)))
    (hVn : ∀ n, ContinuousOn (Vn n) (Metric.closedBall 0 (ρ / δ n)))
    (hlU : CoreC2Locally Un U) (hlV : CoreC2Locally Vn V)
    (hU : Continuous U) (hV : Continuous V)
    (hiU : Integrable (fun x => Real.exp (U x)) coreMeasure)
    (hiV : Integrable (fun x => Real.exp (V x)) coreMeasure) : NormalizedCoreData where
  p := p
  q := q
  r := fun n => ρ / δ n
  Un := Un
  Vn := Vn
  U := U
  V := V
  p_positive := hp
  q_positive := hq
  p_diverges := hpinf
  q_diverges := hqinf
  domain_expands := inner_radius_diverges hρ hδpos hδ
  core_continuous_U := hUn
  core_continuous_V := hVn
  local_U := coreLocallyUniform_of_C2 hlU
  local_V := coreLocallyUniform_of_C2 hlV
  continuous_U := hU
  continuous_V := hV
  finite_mass_U := hiU
  finite_mass_V := hiV

#print axioms coreLocallyUniform_of_C2
#print axioms inner_radius_diverges
#print axioms core_total_eq_normalized_integral


/-- Fully connected conditional instance of Appendix `lem:Pohozaev-no-additional-mass`.
The local convergence hypothesis is expressed by the explicit `C²_loc` seminorm
condition above; the proof uses its zero-order projection. All integrals are real
Bochner integrals on the actual Euclidean plane. The total masses below are the
manuscript's normalized ball integrals, and the conclusion uses unnormalized area. -/
theorem pohozaev_no_additional_mass_C2
    (p q δ : ℕ → ℝ) (ρ : ℝ) (Un Vn : ℕ → Plane → ℝ) (U V : Plane → ℝ)
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hpinf : Tendsto p atTop atTop) (hqinf : Tendsto q atTop atTop)
    (hρ : 0 < ρ) (hδpos : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (hUn : ∀ n, ContinuousOn (Un n) (Metric.closedBall 0 (ρ / δ n)))
    (hVn : ∀ n, ContinuousOn (Vn n) (Metric.closedBall 0 (ρ / δ n)))
    (hlU : CoreC2Locally Un U) (hlV : CoreC2Locally Vn V)
    (hU : Continuous U) (hV : Continuous V)
    (hiU : Integrable (fun x => Real.exp (U x)) coreMeasure)
    (hiV : Integrable (fun x => Real.exp (V x)) coreMeasure)
    (hbaseV : ∀ n x, x ∈ Metric.ball (0 : Plane) (ρ / δ n) → 0 < 1 + Vn n x / p n)
    (hbaseU : ∀ n x, x ∈ Metric.ball (0 : Plane) (ρ / δ n) → 0 < 1 + Un n x / q n)
    {A B : ℝ}
    (htF : Tendsto (fun n => (1 / (2 * Real.pi)) *
      ∫ x in Metric.ball (0 : Plane) (ρ / δ n), (1 + Vn n x / p n) ^ p n) atTop (𝓝 A))
    (htG : Tendsto (fun n => (1 / (2 * Real.pi)) *
      ∫ x in Metric.ball (0 : Plane) (ρ / δ n), (1 + Un n x / q n) ^ q n) atTop (𝓝 B))
    (ha : 2 < ∫ x, Real.exp (V x) ∂coreMeasure)
    (hb : 2 < ∫ x, Real.exp (U x) ∂coreMeasure)
    (hab : (∫ x, Real.exp (V x) ∂coreMeasure) * (∫ x, Real.exp (U x) ∂coreMeasure) =
      2 * ((∫ x, Real.exp (V x) ∂coreMeasure) + (∫ x, Real.exp (U x) ∂coreMeasure)))
    (hAB : A * B ≤ 2 * (A + B)) :
    A = (∫ x, Real.exp (V x) ∂coreMeasure) ∧
    B = (∫ x, Real.exp (U x) ∂coreMeasure) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 ≤ R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (∫ x in {x : Plane | R < ‖x‖ ∧ ‖x‖ < ρ / δ n},
          ((1 + Vn n x / p n) ^ p n + (1 + Un n x / q n) ^ q n)) < ε := by
  let D := normalizedCoreDataOfC2 p q δ ρ Un Vn U V hp hq hpinf hqinf hρ hδpos hδ
    hUn hVn hlU hlV hU hV hiU hiV
  have hFt : Tendsto (fun n => ∫ x, D.F n x ∂coreMeasure) atTop (𝓝 A) := by
    convert htF using 1
    funext n
    exact core_total_eq_normalized_integral (hbaseV n)
  have hGt : Tendsto (fun n => ∫ x, D.G n x ∂coreMeasure) atTop (𝓝 B) := by
    convert htG using 1
    funext n
    exact core_total_eq_normalized_integral (hbaseU n)
  exact D.manuscript_no_additional_mass hFt hGt ha hb hab hAB hbaseV hbaseU

#print axioms pohozaev_no_additional_mass_C2

end PlanarMass







