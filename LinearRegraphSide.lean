import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option warningAsError true

open scoped Topology
open Filter Set

namespace RadialPower.ProjectedLinear

theorem positive_vertical_derivative_regraph_side
    {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hF : ContDiffAt ℝ 1 F (0, 0))
    (hpos : 0 < fderiv ℝ F (0, 0) (0, 1))
    (hg : ContinuousAt g 0) (hg0 : g 0 = 0)
    (hgraph : ∀ᶠ s in 𝓝 (0 : ℝ), F (s, g s) = 0) :
    ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ),
      (0 < F z ↔ g z.1 < z.2) := by
  have hvertical :
      ContinuousAt (fun z : ℝ × ℝ => fderiv ℝ F z (0, 1)) (0, 0) :=
    (hF.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have hpositive :
      ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ),
        0 < fderiv ℝ F z (0, 1) :=
    hvertical.tendsto.eventually (Ioi_mem_nhds hpos)
  have hlocal :
      ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ),
        DifferentiableAt ℝ F z ∧ 0 < fderiv ℝ F z (0, 1) := by
    filter_upwards [hF.eventually (by norm_num), hpositive] with z hz hp
    exact ⟨hz.differentiableAt (by norm_num), hp⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hlocal
  have hrectangle (s y : ℝ) (hs : |s| < r) (hy : |y| < r) :
      DifferentiableAt ℝ F (s, y) ∧
        0 < fderiv ℝ F (s, y) (0, 1) := by
    apply hball
    change dist (s, y) (0, 0) < r
    simpa [dist_eq_norm, Prod.norm_def, Real.norm_eq_abs] using max_lt hs hy
  have hslice (s : ℝ) (hs : |s| < r) (y : ℝ)
      (hy : y ∈ Set.Ioo (-r) r) :
      HasDerivAt (fun t : ℝ => F (s, t))
        (fderiv ℝ F (s, y) (0, 1)) y := by
    have hpair :
        HasDerivAt (fun t : ℝ => (s, t)) (0, 1) y :=
      (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
    exact (hrectangle s y hs (abs_lt.mpr hy)).1.hasFDerivAt.comp_hasDerivAt y hpair
  have hmono (s : ℝ) (hs : |s| < r) :
      StrictMonoOn (fun y : ℝ => F (s, y)) (Set.Ioo (-r) r) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo (-r) r)
    · intro y hy
      exact (hslice s hs y hy).continuousAt.continuousWithinAt
    · intro y hy
      have hy' : y ∈ Set.Ioo (-r) r := by
        simpa only [interior_Ioo] using hy
      rw [(hslice s hs y hy').deriv]
      exact (hrectangle s y hs (abs_lt.mpr hy')).2
  have habs : ContinuousAt (fun s : ℝ => |s|) (0 : ℝ) :=
    continuous_abs.continuousAt
  have hsnear : ∀ᶠ s : ℝ in 𝓝 0, |s| < r :=
    habs.eventually (gt_mem_nhds (by simpa only [abs_zero] using hr))
  have hgnear : ∀ᶠ s : ℝ in 𝓝 0, |g s| < r :=
    hg.abs.eventually (gt_mem_nhds (by simpa only [hg0,abs_zero] using hr))
  have hfirst :
      ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ), |z.1| < r :=
    (continuousAt_fst : ContinuousAt (Prod.fst : ℝ×ℝ→ℝ) (0,0)).tendsto.eventually hsnear
  have hsecond :
      ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ), |z.2| < r :=
    (continuousAt_snd : ContinuousAt (Prod.snd : ℝ×ℝ→ℝ) (0,0)).tendsto.eventually hsnear
  have hgraphnear :
      ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ), F (z.1, g z.1) = 0 :=
    (continuousAt_fst : ContinuousAt (Prod.fst : ℝ×ℝ→ℝ) (0,0)).tendsto.eventually hgraph
  have hgraphheight :
      ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ), |g z.1| < r :=
    (continuousAt_fst : ContinuousAt (Prod.fst : ℝ×ℝ→ℝ) (0,0)).tendsto.eventually hgnear
  filter_upwards [hfirst, hsecond, hgraphnear, hgraphheight]
    with z hs hy hz hgy
  have hcompare :=
    (hmono z.1 hs).lt_iff_lt (abs_lt.mp hgy) (abs_lt.mp hy)
  simpa only [hz, Prod.mk.eta] using hcompare

end RadialPower.ProjectedLinear
