import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace RadialPower.SignedGreen

/-- The real double-limsup hypothesis yields a single large radius with an
eventually small tail. The bound is explicit, so conditional real `limsup`
cannot silently discard an unbounded sequence. -/
theorem radius_eventual_small_of_limsup {a : ℝ → ℕ → ℝ} {C : ℝ}
    (hC : ∀ R > 0, ∀ n, a R n ≤ C)
    (ht : Tendsto (fun R => Filter.limsup (a R) atTop) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ᶠ n in atTop, a R n < ε := by
  have hh := ht.eventually (gt_mem_nhds hε)
  obtain ⟨R, hR, hsmall⟩ := (eventually_gt_atTop (0 : ℝ) |>.and hh).exists
  exact ⟨R, hR, eventually_lt_of_limsup_lt hsmall
    (isBoundedUnder_of ⟨C, hC R hR⟩)⟩

/-- Finite moving, shrinking cores eventually lie in arbitrarily small
fixed-radius cores around their limiting centers. -/
theorem moving_cores_eventually_subset {X I : Type*} [PseudoMetricSpace X] [Finite I]
    (ξ : I → X) (ξn : I → ℕ → X) (δ : I → ℕ → ℝ)
    (hξ : ∀ i, Tendsto (ξn i) atTop (𝓝 (ξ i)))
    (hδ : ∀ i, Tendsto (δ i) atTop (𝓝 0))
    (R : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, (⋃ i, Metric.ball (ξn i n) (R * δ i n)) ⊆
      ⋃ i, Metric.ball (ξ i) r := by
  have hi (i : I) : ∀ᶠ n in atTop,
      dist (ξn i n) (ξ i) < r/2 ∧ R * δ i n < r/2 := by
    have ha := (hξ i).eventually (Metric.ball_mem_nhds _ (half_pos hr))
    have hb : Tendsto (fun n => R * δ i n) atTop (𝓝 0) := by
      simpa using (hδ i).const_mul R
    exact ha.and (hb.eventually (gt_mem_nhds (half_pos hr)))
  filter_upwards [eventually_all.2 hi] with n hn
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  refine mem_iUnion.2 ⟨i, ?_⟩
  change dist x (ξ i) < r
  calc
    dist x (ξ i) ≤ dist x (ξn i n) + dist (ξn i n) (ξ i) := dist_triangle _ _ _
    _ < R * δ i n + r/2 := add_lt_add hi (hn i).1
    _ < r := by linarith [(hn i).2]

/-- A nonnegative sequence dominated eventually by every small chosen-radius
tail tends to zero. This preserves the order of the two limiting operations. -/
theorem tendsto_zero_of_limsup_tightness {a : ℝ → ℕ → ℝ} {b : ℕ → ℝ} {C : ℝ}
    (hC : ∀ R > 0, ∀ n, a R n ≤ C)
    (ht : Tendsto (fun R => Filter.limsup (a R) atTop) atTop (𝓝 0))
    (hb : ∀ n, 0 ≤ b n)
    (hle : ∀ R > 0, ∀ᶠ n in atTop, b n ≤ a R n) :
    Tendsto b atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro c hc
    exact Eventually.of_forall fun n => hc.trans_le (hb n)
  · intro c hc
    obtain ⟨R, hR, he⟩ := radius_eventual_small_of_limsup hC ht hc
    filter_upwards [hle R hR, he] with n hn hm
    exact hn.trans_lt hm

end RadialPower.SignedGreen
