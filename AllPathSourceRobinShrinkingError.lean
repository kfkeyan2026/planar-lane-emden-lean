import Mathlib

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarPDE.AllPathSourceRobin

theorem constant_eq_of_shrinking_error {C L R A B : ℝ} (hR : 0<R)
    (hb : ∀r:ℝ,0<r → r≤R → |C-L|≤A*r+B*r^2) : C=L := by
  have ht : Tendsto (fun r:ℝ=>A*r+B*r^2) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    have hc : Continuous (fun r:ℝ=>A*r+B*r^2) :=
      (continuous_const.mul continuous_id).add (continuous_const.mul (continuous_id.pow 2))
    have hh := hc.tendsto (0:ℝ)
    simpa only [mul_zero,zero_pow (by norm_num : (2:ℕ)≠0),add_zero] using
      hh.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠr:ℝ in 𝓝[>] (0:ℝ),|C-L|≤A*r+B*r^2 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with r hr hrR
    exact hb r hr hrR.le
  have hh : |C-L|≤0 := le_of_tendsto_of_tendsto tendsto_const_nhds ht he
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))

end PlanarPDE.AllPathSourceRobin
