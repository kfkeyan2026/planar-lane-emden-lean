import DiskEndpointInnerTailBound
import Mathlib.Topology.Sequences

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower
open scoped Topology
namespace DiskEndpointInner

/-- Compactness promotes the bounds on every convergent parameter
subsequence to a bound along the original, possibly oscillating, path. -/
theorem compact_parameter_eventual_bound {τ F : ℕ → ℝ} {T : ℝ}
    (hτ : ∀ᶠ n in atTop,τ n ∈ Icc 0 T)
    (hsub : ∀j : ℕ → ℕ,Tendsto j atTop atTop → ∀σ∈Icc 0 T,
      Tendsto (τ ∘ j) atTop (𝓝 σ) → ∃C : ℝ,∀ᶠ n in atTop,|F (j n)| ≤ C) :
    ∃C : ℝ,0 < C ∧ ∀ᶠ n in atTop,|F n| ≤ C := by
  classical
  suffices hh : ∃C : ℝ,∃N : ℕ,∀n≥N,|F n| ≤ C by
    obtain ⟨C,N,hC⟩ := hh
    refine ⟨|C|+1,by positivity,eventually_atTop.2 ⟨N,?_⟩⟩
    intro n hn
    exact (hC n hn).trans (by linarith [le_abs_self C])
  by_contra hnot
  push Not at hnot
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 hτ
  choose j hj hbad using fun n : ℕ => hnot (n:ℝ) (max n N₀)
  have hjt : Tendsto j atTop atTop := tendsto_atTop_mono
    (fun n => (le_max_left n N₀).trans (hj n)) tendsto_id
  have hmem (n : ℕ) : τ (j n) ∈ Icc 0 T :=
    hN₀ (j n) ((le_max_right n N₀).trans (hj n))
  obtain ⟨σ,hσ,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  let k := j ∘ φ
  have hkt : Tendsto k atTop atTop := hjt.comp hφ.tendsto_atTop
  obtain ⟨C,hC⟩ := hsub k hkt σ hσ hlim
  have hreal : Tendsto (fun n => (φ n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  obtain ⟨n,hn,hcn⟩ := (hC.and (hreal.eventually_gt_atTop C)).exists
  have hb := hbad (φ n)
  change |F (j (φ n))| ≤ C at hn
  linarith

end DiskEndpointInner

