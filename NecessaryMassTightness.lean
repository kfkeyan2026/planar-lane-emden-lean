import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

namespace RadialPower.LocalDefects

open Set Filter Metric MeasureTheory
open scoped Topology

abbrev E := EuclideanSpace ℝ (Fin 2)

theorem ordinary_tightness_mass_convergence
    (f : ℕ → E → ℝ) (F : E → ℝ)
    (hfi : ∀ n, Integrable (f n))
    (hfn : ∀ n x, 0 ≤ f n x)
    (hFc : Continuous F)
    (hFn : ∀ x, 0 ≤ F x)
    (hloc : ∀ K : ℝ, 0 < K →
      Tendsto
        (fun n => ∫ x in closedBall (0 : E) K, f n x)
        atTop (nhds (∫ x in closedBall (0 : E) K, F x)))
    (htight : ∀ ε : ℝ, 0 < ε →
      ∃ K : ℝ, 0 < K ∧
        ∀ᶠ n in atTop,
          (∫ x in (closedBall (0 : E) K)ᶜ, f n x) ≤ ε) :
    Integrable F ∧
      Tendsto (fun n => ∫ x, f n x) atTop (nhds (∫ x, F x)) ∧
      ∃ M : ℝ, 0 ≤ M ∧
        ∀ᶠ n in atTop, (∫ x, f n x) ≤ M := by
  obtain ⟨K₀, hK₀, htail₀⟩ := htight 1 (by norm_num)
  let L : ℝ := ∫ x in closedBall (0 : E) K₀, F x
  let M : ℝ := max 0 (L + 2)
  have hMnonneg : 0 ≤ M := le_max_left _ _
  have hcore₀ :
      ∀ᶠ n in atTop,
        dist (∫ x in closedBall (0 : E) K₀, f n x) L < 1 :=
    (Metric.tendsto_nhds.mp (hloc K₀ hK₀)) 1 (by norm_num)
  have hmass : ∀ᶠ n in atTop, (∫ x, f n x) ≤ M := by
    filter_upwards [htail₀, hcore₀] with n hn hc
    have hc' :
        |(∫ x in closedBall (0 : E) K₀, f n x) - L| < 1 := by
      simpa only [Real.dist_eq] using hc
    have hsplit := integral_add_compl
      (s := closedBall (0 : E) K₀) measurableSet_closedBall (hfi n)
    have hupper : (∫ x, f n x) ≤ L + 2 := by
      have := (abs_lt.mp hc').2
      linarith
    exact hupper.trans (le_max_right _ _)

  have hballBound :
      ∀ R : ℝ, 0 < R →
        (∫ x in closedBall (0 : E) R, F x) ≤ M := by
    intro R hR
    apply le_of_tendsto (hloc R hR)
    filter_upwards [hmass] with n hn
    exact (setIntegral_le_integral (hfi n)
      (Filter.Eventually.of_forall (hfn n))).trans hn

  let r : ℕ → ℝ := fun i => (i : ℝ) + 1
  have hr : Tendsto r atTop atTop := by
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hcover :
      AECover volume atTop (fun i => closedBall (0 : E) (r i)) :=
    aecover_closedBall hr
  have hFint : Integrable F := by
    apply hcover.integrable_of_integral_bounded_of_nonneg_ae M
    · intro i
      exact hFc.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E) (r i))
    · exact Filter.Eventually.of_forall hFn
    · exact Filter.Eventually.of_forall fun i =>
        hballBound (r i) (by dsimp [r]; positivity)

  have hFcore :
      Tendsto (fun i => ∫ x in closedBall (0 : E) (r i), F x)
        atTop (nhds (∫ x, F x)) :=
    hcover.integral_tendsto_of_countably_generated hFint

  refine ⟨hFint, ?_, M, hMnonneg, hmass⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε / 3 := by linarith
  obtain ⟨K, hK, htail⟩ := htight (ε / 3) hδ
  have hlarge : ∀ᶠ i in atTop, K ≤ r i :=
    hr.eventually (eventually_ge_atTop K)
  have happrox :
      ∀ᶠ i in atTop,
        dist (∫ x in closedBall (0 : E) (r i), F x) (∫ x, F x) <
          ε / 3 :=
    (Metric.tendsto_nhds.mp hFcore) (ε / 3) hδ
  obtain ⟨i, hiK, hiapprox⟩ := (hlarge.and happrox).exists
  let R : ℝ := r i
  have hKR : K ≤ R := hiK
  have hR : 0 < R := lt_of_lt_of_le hK hKR
  have hFapprox :
      |(∫ x in closedBall (0 : E) R, F x) - (∫ x, F x)| <
        ε / 3 := by
    simpa only [Real.dist_eq] using hiapprox
  have hFsplit := integral_add_compl
    (s := closedBall (0 : E) R) measurableSet_closedBall hFint
  have hFtailNonneg :
      0 ≤ ∫ x in (closedBall (0 : E) R)ᶜ, F x :=
    integral_nonneg (fun x => hFn x)
  have hFtail :
      (∫ x in (closedBall (0 : E) R)ᶜ, F x) < ε / 3 := by
    have := (abs_lt.mp hFapprox).1
    linarith
  have hcore :
      ∀ᶠ n in atTop,
        dist (∫ x in closedBall (0 : E) R, f n x)
          (∫ x in closedBall (0 : E) R, F x) < ε / 3 :=
    (Metric.tendsto_nhds.mp (hloc R hR)) (ε / 3) hδ
  filter_upwards [htail, hcore] with n hn hc
  have hc' :
      |(∫ x in closedBall (0 : E) R, f n x) -
        (∫ x in closedBall (0 : E) R, F x)| < ε / 3 := by
    simpa only [Real.dist_eq] using hc
  have hsubset :
      (closedBall (0 : E) R)ᶜ ⊆ (closedBall (0 : E) K)ᶜ :=
    compl_subset_compl.mpr (closedBall_subset_closedBall hKR)
  have htailMono :
      (∫ x in (closedBall (0 : E) R)ᶜ, f n x) ≤
        ∫ x in (closedBall (0 : E) K)ᶜ, f n x := by
    apply setIntegral_mono_set (hfi n).integrableOn
    · exact Filter.Eventually.of_forall (hfn n)
    · exact Filter.Eventually.of_forall fun x hx => hsubset hx
  have hnTail :
      (∫ x in (closedBall (0 : E) R)ᶜ, f n x) ≤ ε / 3 :=
    htailMono.trans hn
  have hnTailNonneg :
      0 ≤ ∫ x in (closedBall (0 : E) R)ᶜ, f n x :=
    integral_nonneg (fun x => hfn n x)
  have hnsplit := integral_add_compl
    (s := closedBall (0 : E) R) measurableSet_closedBall (hfi n)
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor
  · have := (abs_lt.mp hc').1
    linarith
  · have := (abs_lt.mp hc').2
    linarith

end RadialPower.LocalDefects
