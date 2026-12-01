import GeneralEndpointSourceOriginalStatement
import Mathlib.Topology.Sequences

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter
open scoped Topology

namespace PlanarPDE.DiskAllPath

/-- The compact coordinate q/(p+q) genuinely reduces an arbitrary path to
the two endpoints or a finite positive ratio. The callbacks apply to
cofinal maps, so selecting a bad subsequence cannot hide oscillating ratios. -/
theorem ratio_compactification_zero {p q F : ℕ → ℝ}
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (hzero : ∀ j : ℕ → ℕ, Tendsto j atTop atTop →
      Tendsto (fun n => q (j n)/p (j n)) atTop (𝓝 0) →
      Tendsto (F ∘ j) atTop (𝓝 0))
    (hinfty : ∀ j : ℕ → ℕ, Tendsto j atTop atTop →
      Tendsto (fun n => q (j n)/p (j n)) atTop atTop →
      Tendsto (F ∘ j) atTop (𝓝 0))
    (hfinite : ∀ j : ℕ → ℕ, Tendsto j atTop atTop → ∀ k : ℝ, 0 < k →
      Tendsto (fun n => q (j n)/p (j n)) atTop (𝓝 k) →
      Tendsto (F ∘ j) atTop (𝓝 0)) :
    Tendsto F atTop (𝓝 0) := by
  classical
  let t := fun n => q n/(p n+q n)
  have htm (n : ℕ) : t n ∈ Icc (0:ℝ) 1 := by
    refine ⟨(div_pos (hq n) (add_pos (hp n) (hq n))).le,?_⟩
    exact (div_le_one (add_pos (hp n) (hq n))).mpr (by linarith [hp n])
  have hrat (n : ℕ) : t n/(1-t n) = q n/p n := by
    dsimp only [t]
    have hp0 := (hp n).ne'
    have hs0 := (add_pos (hp n) (hq n)).ne'
    field_simp [hp0,hs0]
    ring
  have hinv (n : ℕ) : (1-t n)/t n = p n/q n := by
    dsimp only [t]
    have hq0 := (hq n).ne'
    have hs0 := (add_pos (hp n) (hq n)).ne'
    field_simp [hq0,hs0]
    ring
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε,hε,hbad⟩ := hnot
  choose j hj hb using hbad
  have hjt : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  obtain ⟨a,ha,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq (fun n => htm (j n))
  let k := j ∘ φ
  have hkt : Tendsto k atTop atTop := hjt.comp hφ.tendsto_atTop
  have htl : Tendsto (fun n => t (k n)) atTop (𝓝 a) := hlim
  have hfl : Tendsto (F ∘ k) atTop (𝓝 0) := by
    by_cases ha1 : a = 1
    · have hu : Tendsto (fun n => p (k n)/q (k n)) atTop (𝓝 (0:ℝ)) := by
        have hh := ((tendsto_const_nhds (x := (1:ℝ))).sub htl).div htl (by simp [ha1] : a ≠ 0)
        change Tendsto (fun n => (1-t (k n))/t (k n)) atTop (𝓝 ((1-a)/a)) at hh
        simpa only [ha1,sub_self,zero_div,hinv] using hh
      exact hinfty k hkt (inverse_ratio_tendsto_atTop_of_ratio_zero
        (hqt.comp hkt) (hpt.comp hkt) hu)
    · have haL : a < 1 := lt_of_le_of_ne ha.2 ha1
      have hda : 1-a ≠ 0 := (sub_pos.mpr haL).ne'
      have hr : Tendsto (fun n => q (k n)/p (k n)) atTop (𝓝 (a/(1-a))) := by
        have hh := htl.div ((tendsto_const_nhds (x := (1:ℝ))).sub htl) hda
        change Tendsto (fun n => t (k n)/(1-t (k n))) atTop (𝓝 (a/(1-a))) at hh
        simpa only [hrat] using hh
      by_cases ha0 : a = 0
      · apply hzero k hkt
        simpa only [ha0,zero_div] using hr
      · exact hfinite k hkt (a/(1-a))
          (div_pos (lt_of_le_of_ne ha.1 (Ne.symm ha0)) (sub_pos.mpr haL)) hr
  have hevent : ∀ᶠ n in atTop, dist (F (k n)) 0 < ε :=
    hfl.eventually (Metric.ball_mem_nhds 0 hε)
  obtain ⟨n,hn⟩ := hevent.exists
  exact (not_lt_of_ge (hb (φ n))) hn

end PlanarPDE.DiskAllPath
