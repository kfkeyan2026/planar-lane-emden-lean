import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set Filter
open scoped Topology
noncomputable section

namespace RadialPower.LinearInverse

/-- Positive values of a continuous half-line function that vanishes at both
ends yield an attained positive maximum in the open half-line. -/
theorem positive_halfline_maximum {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0))
    (hzero : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hinfty : Tendsto f atTop (𝓝 0)) {x : ℝ}
    (hx : 0 < x) (hfx : 0 < f x) :
    ∃ y > 0, 0 < f y ∧ ∀ t > 0, f t ≤ f y := by
  obtain ⟨d, hd, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hzero.eventually (eventually_lt_nhds hfx))
  have hd0 : 0 < d := hd
  obtain ⟨R, hlarge⟩ := eventually_atTop.mp
    (hinfty.eventually (eventually_lt_nhds hfx))
  let a := min (d / 2) (x / 2)
  let b := max (R + 1) (x + 1)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hax : a ≤ x := (min_le_right _ _).trans (by linarith)
  have hxb : x ≤ b := (show x ≤ x + 1 by linarith).trans (le_max_right _ _)
  have hc : ContinuousOn f (Icc a b) := hf.mono (fun t ht => ha.trans_le ht.1)
  obtain ⟨y, hy, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hax, hxb⟩ hc
  have hxy : f x ≤ f y := hm ⟨hax, hxb⟩
  refine ⟨y, ha.trans_le hy.1, hfx.trans_le hxy, ?_⟩
  intro t ht
  by_cases hta : t < a
  · have htd : t < d := hta.trans_le ((min_le_left _ _).trans (by linarith))
    exact (hsmall ⟨ht, htd⟩).le.trans hxy
  by_cases hbt : b < t
  · have hRt : R ≤ t := (show R ≤ R + 1 by linarith).trans
      ((le_max_left _ _).trans hbt.le)
    exact (hlarge t hRt).le.trans hxy
  exact hm ⟨le_of_not_gt hta, le_of_not_gt hbt⟩

end RadialPower.LinearInverse
