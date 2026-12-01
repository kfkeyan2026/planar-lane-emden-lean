import Mathlib

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Set Filter Metric
open scoped Topology

namespace RadialPower.TubeUniqueness.Archon

theorem log_rate_eventually_in_neighborhood
    {E : Type*} [NormedAddCommGroup E]
    (x0 : E) (U : Set E) (hU : U ∈ nhds x0)
    (D : ℝ) (_hD : 0 ≤ D) :
    ∃ P : ℝ, 0 < P ∧
      ∀ p : ℝ, P ≤ p →
        ∀ x : E, ‖x - x0‖ ≤ D * Real.log p / p → x ∈ U := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hlog :
      Tendsto (fun p : ℝ => Real.log p / p) atTop (nhds 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlim :
      Tendsto (fun p : ℝ => D * Real.log p / p) atTop (nhds 0) := by
    simpa only [mul_zero, mul_div_assoc] using
      (tendsto_const_nhds.mul hlog :
        Tendsto (fun p : ℝ => D * (Real.log p / p))
          atTop (nhds (D * 0)))
  have hev : ∀ᶠ p : ℝ in atTop, D * Real.log p / p < r :=
    hlim.eventually (gt_mem_nhds hr)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max a 1, lt_of_lt_of_le zero_lt_one (le_max_right a 1), ?_⟩
  intro p hp x hx
  apply hball
  change dist x x0 < r
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hx (ha p (le_trans (le_max_left a 1) hp))

end RadialPower.TubeUniqueness.Archon
