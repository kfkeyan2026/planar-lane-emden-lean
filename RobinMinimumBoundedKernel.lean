import CommonConcentrationDiracTails
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PlanarPDE.RobinMinimum

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem bounded_integral_near_point (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → ℝ} (hi : Integrable f μ) {M ε : ℝ} (hε : 0 ≤ ε)
    (hM : ∀x,‖f x‖ ≤ M) (a : X) {r : ℝ}
    (hnear : ∀x∈ball a r,‖f x-f a‖ ≤ ε) :
    ‖(∫x,f x ∂μ)-f a‖ ≤ ε+(M+‖f a‖)*μ.real (ball a r)ᶜ := by
  have his : Integrable (fun x => f x-f a) μ := hi.sub (integrable_const _)
  have he : (∫x,f x ∂μ)-f a = ∫x,f x-f a ∂μ := by
    rw [integral_sub hi (integrable_const _)];simp
  rw [he,← integral_add_compl measurableSet_ball his]
  have hn : ‖∫x in ball a r,f x-f a ∂μ‖ ≤ ε*μ.real (ball a r) := by
    apply norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hnear x hx
  have hf : ‖∫x in (ball a r)ᶜ,f x-f a ∂μ‖ ≤
      (M+‖f a‖)*μ.real (ball a r)ᶜ := by
    apply norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _)
    exact Eventually.of_forall fun x => (norm_sub_le _ _).trans (add_le_add (hM x) le_rfl)
  have hn' : ε*μ.real (ball a r) ≤ ε := by
    simpa using mul_le_mul_of_nonneg_left (measureReal_le_one (μ:=μ) (s:=ball a r)) hε
  exact (norm_add_le _ _).trans (add_le_add (hn.trans hn') hf)

theorem bounded_integral_tendsto_of_ball_tails
    (μ : ℕ → Measure X) [∀n,IsProbabilityMeasure (μ n)]
    {f : X → ℝ} (hi : ∀n,Integrable f (μ n)) {M : ℝ}
    (hM : ∀x,‖f x‖ ≤ M) {a : X} (hc : ContinuousAt f a)
    (htail : ∀r>0,Tendsto (fun n => (μ n).real (ball a r)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫x,f x ∂μ n) atTop (𝓝 (f a)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨r,hr,hnear⟩ := Metric.continuousAt_iff.mp hc (ε/2) (by positivity)
  have ht : Tendsto (fun n => (M+‖f a‖)*(μ n).real (ball a r)ᶜ)
      atTop (𝓝 0) := by
    simpa using (htail r hr).const_mul (M+‖f a‖)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (ht.eventually (Iio_mem_nhds (by positivity : 0 < ε/2)))
  refine ⟨N,fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hb := bounded_integral_near_point (μ n) (hi n) (by positivity : 0 ≤ ε/2)
    hM a (fun x hx => by simpa only [dist_eq_norm] using (hnear hx).le)
  linarith [hN n hn]

omit [BorelSpace X] [BorelSpace Y] in
theorem product_ball_complement_bound
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a : X) (b : Y) (r : ℝ) :
    (μ.prod ν).real (ball (a,b) r)ᶜ ≤
      μ.real (ball a r)ᶜ+ν.real (ball b r)ᶜ := by
  have he : (ball (a,b) r)ᶜ = ((ball a r)ᶜ ×ˢ (univ : Set Y)) ∪
      ((univ : Set X) ×ˢ (ball b r)ᶜ) := by
    rw [← ball_prod_same]
    ext z
    simp only [mem_compl_iff,mem_prod,mem_union,mem_univ,and_true,true_and]
    tauto
  rw [he]
  have hh := measureReal_union_le (μ:=μ.prod ν)
    ((ball a r)ᶜ ×ˢ (univ : Set Y)) ((univ : Set X) ×ˢ (ball b r)ᶜ)
  simpa [measureReal_prod_prod] using hh

theorem bounded_kernel_integral_tendsto [SecondCountableTopology X] [SecondCountableTopology Y]
    (μ : ℕ → ProbabilityMeasure X) (ν : ℕ → ProbabilityMeasure Y)
    {a : X} {b : Y} (hμ : Tendsto μ atTop (𝓝 (diracProba a)))
    (hν : Tendsto ν atTop (𝓝 (diracProba b)))
    {K : X × Y → ℝ} (hi : ∀n,Integrable K ((μ n : Measure X).prod (ν n : Measure Y)))
    {M : ℝ} (hM : ∀z,‖K z‖ ≤ M) (hc : ContinuousAt K (a,b)) :
    Tendsto (fun n => ∫z,K z ∂((μ n : Measure X).prod (ν n : Measure Y)))
      atTop (𝓝 (K (a,b))) := by
  apply bounded_integral_tendsto_of_ball_tails _ hi hM hc
  intro r hr
  have ht := (CommonConcentration.probability_real_compl_ball_tendsto_zero hμ hr).add
    (CommonConcentration.probability_real_compl_ball_tendsto_zero hν hr)
  apply squeeze_zero (fun _ => measureReal_nonneg) (fun n =>
    product_ball_complement_bound (μ n) (ν n) a b r)
  simpa only [add_zero] using ht

end PlanarPDE.RobinMinimum
