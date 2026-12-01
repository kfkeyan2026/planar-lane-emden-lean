import NormalizedBoundaryKelvinReflection
import DiskSolutionComparison

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology

namespace PlanarPDE.DiskAllPositive
open NormalizedBoundary

theorem disk_cap_preconnected (e : Plane) (s : ℝ) :
    IsPreconnected (reflectionCap unitDisk.region e s) := by
  exact ((convex_ball (0 : Plane) 1).inter
    (convex_halfSpace_lt ⟨(innerSL ℝ e).map_add, (innerSL ℝ e).map_smul⟩ s)).isPreconnected

theorem disk_cap_reflects {e : Plane} (he : ‖e‖ = 1) {s : ℝ} (hs : s ≤ 0) :
    MapsTo (planeReflection e s) (reflectionCap unitDisk.region e s) unitDisk.region := by
  intro x hx
  have hxnorm : ‖x‖ < 1 := by
    simpa only [unitDisk, Metric.mem_ball, dist_zero_right] using hx.1
  have hsq : ‖planeReflection e s x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [planeReflection_norm_sq he]
    have hh := mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr hx.2.le)
    nlinarith
  have hn := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  simpa only [unitDisk, Metric.mem_ball, dist_zero_right] using hn.trans_lt hxnorm

theorem disk_cap_initial_empty {e : Plane} (he : ‖e‖ = 1) {s : ℝ} (hs : s ≤ -1) :
    reflectionCap unitDisk.region e s = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hxnorm : ‖x‖ < 1 := by
    simpa only [unitDisk, Metric.mem_ball, dist_zero_right] using hx.1
  have hb := neg_le_of_abs_le (abs_real_inner_le_norm e x)
  rw [he, one_mul] at hb
  have hinner : ⟪e, x⟫_ℝ < s := hx.2
  linarith

theorem disk_cap_boundary_base {e : Plane} (he : ‖e‖ = 1) {s : ℝ}
    (hs : -1 < s) (hs0 : s < 0) :
    -e ∈ closure (reflectionCap unitDisk.region e s) ∧
      -e ∈ frontier unitDisk.region ∧ planeReflection e s (-e) ∈ unitDisk.region := by
  have hi : (-1 : ℝ) ∈ closure (Ioo (-1 : ℝ) s) := by
    rw [closure_Ioo (ne_of_lt hs)]
    exact ⟨le_rfl, hs.le⟩
  have hc : Continuous (fun t : ℝ => t • e) := continuous_id.smul continuous_const
  have him : (fun t : ℝ => t • e) '' Ioo (-1 : ℝ) s ⊆
      reflectionCap unitDisk.region e s := by
    rintro x ⟨t, ht, rfl⟩
    constructor
    · change ‖t • e - (0 : Plane)‖ < 1
      rw [sub_zero, norm_smul, Real.norm_eq_abs, he, mul_one]
      exact abs_lt.mpr ⟨ht.1, ht.2.trans (by linarith)⟩
    · change ⟪e, t • e⟫_ℝ < s
      simpa only [inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
        using ht.2
  have hcbase := closure_mono him (mem_closure_image hc.continuousAt hi)
  refine ⟨by simpa only [neg_one_smul] using hcbase, ?_, ?_⟩
  · simpa only [unitDisk_frontier, Metric.mem_sphere, dist_zero_right, norm_neg] using he
  · have hform : planeReflection e s (-e) = (2*s+1) • e := by
      rw [planeReflection_formula he]
      simp only [inner_neg_right, real_inner_self_eq_norm_sq, he, one_pow]
      module
    rw [hform]
    change ‖(2*s+1) • e - (0 : Plane)‖ < 1
    rw [sub_zero, norm_smul, Real.norm_eq_abs, he, mul_one]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

end PlanarPDE.DiskAllPositive
