import DiskAllPositiveStrongMinimum
import DiskAllPositiveCapGeometry

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology

namespace PlanarPDE.DiskAllPositive
open NormalizedBoundary

def ReflectedOrder {p q : ℝ} (S : Solution unitDisk p q) (e : Plane) (s : ℝ) : Prop :=
  ∀ x ∈ reflectionCap unitDisk.region e s,
    S.u x ≤ S.u (planeReflection e s x) ∧ S.v x ≤ S.v (planeReflection e s x)

private theorem strict_disk_difference {f : Plane → ℝ} (hc : Continuous f)
    (hf : ∀ x ∈ unitDisk.region, ContDiffAt ℝ 2 f x)
    (hp : ∀ x ∈ unitDisk.region, 0 < f x)
    (hb : ∀ x ∈ frontier unitDisk.region, f x = 0)
    {e : Plane} (he : ‖e‖ = 1) {s : ℝ} (hs : s < 0)
    (horder : ∀ x ∈ reflectionCap unitDisk.region e s, f x ≤ f (planeReflection e s x))
    (hlap : ∀ x ∈ reflectionCap unitDisk.region e s,
      Laplacian.laplacian (fun y => f (planeReflection e s y) - f y) x ≤ 0) :
    ∀ x ∈ reflectionCap unitDisk.region e s, f x < f (planeReflection e s x) := by
  intro x hx
  by_cases hstart : s ≤ -1
  · have hh := disk_cap_initial_empty he hstart
    rw [hh] at hx
    exact hx.elim
  have hsm : -1 < s := lt_of_not_ge hstart
  have hreflect := disk_cap_reflects he hs.le
  let w : Plane → ℝ := fun y => f (planeReflection e s y) - f y
  have hw : ContDiffOn ℝ 2 w (reflectionCap unitDisk.region e s) := by
    intro y hy
    exact (((hf _ (hreflect hy)).comp y
      ((planeReflection_contDiff e s).contDiffAt.of_le (by norm_num))).sub
      (hf y hy.1)).contDiffWithinAt
  have hnonneg : ∀ y ∈ reflectionCap unitDisk.region e s, 0 ≤ w y :=
    fun y hy => sub_nonneg.mpr (horder y hy)
  by_contra hnot
  have hwzero : w x = 0 := by
    exact sub_eq_zero.mpr (le_antisymm (le_of_not_gt hnot) (horder x hx))
  have hall := superharmonic_zero_rigidity
    (reflectionCap_isOpen unitDisk.isOpen e s) (disk_cap_preconnected e s)
    hw hnonneg hlap hx hwzero
  have hwc : Continuous w := (hc.comp (planeReflection_contDiff e s).continuous).sub hc
  have heq : ∀ y ∈ closure (reflectionCap unitDisk.region e s), w y = 0 :=
    closure_minimal hall (isClosed_eq hwc continuous_const)
  obtain ⟨hbase, hfront, hinside⟩ := disk_cap_boundary_base he hsm hs
  have hzero := heq (-e) hbase
  change f (planeReflection e s (-e)) - f (-e) = 0 at hzero
  rw [hb _ hfront] at hzero
  linarith [hp _ hinside]

/-- The reflected comparison for the actual unweighted PDE is strict before
the moving plane reaches the center. The circular boundary excludes the
identically-zero alternative of the strong minimum principle. -/
theorem reflected_strict_order {p q : ℝ} (S : Solution unitDisk p q)
    (hu : Continuous S.u) (hv : Continuous S.v) (hp : 0 ≤ p) (hq : 0 ≤ q)
    {e : Plane} (he : ‖e‖ = 1) {s : ℝ} (hs : s < 0)
    (horder : ReflectedOrder S e s) :
    ∀ x ∈ reflectionCap unitDisk.region e s,
      S.u x < S.u (planeReflection e s x) ∧ S.v x < S.v (planeReflection e s x) := by
  have hreflect := disk_cap_reflects he hs.le
  have hlu : ∀ x ∈ reflectionCap unitDisk.region e s,
      Laplacian.laplacian (fun y => S.u (planeReflection e s y) - S.u y) x ≤ 0 := by
    intro x hx
    have hc := ((S.smooth_u _ (hreflect hx)).comp x
      ((planeReflection_contDiff e s).contDiffAt.of_le (by norm_num))).laplacian_sub
      (S.smooth_u x hx.1)
    change Laplacian.laplacian (fun y => S.u (planeReflection e s y) - S.u y) x = _ at hc
    rw [hc]
    simp only [Function.comp_def, planeReflection_laplacian]
    have hr := Real.rpow_le_rpow (S.positive_v x hx.1).le (horder x hx).2 hp
    linarith [S.equation_u x hx.1, S.equation_u _ (hreflect hx)]
  have hlv : ∀ x ∈ reflectionCap unitDisk.region e s,
      Laplacian.laplacian (fun y => S.v (planeReflection e s y) - S.v y) x ≤ 0 := by
    intro x hx
    have hc := ((S.smooth_v _ (hreflect hx)).comp x
      ((planeReflection_contDiff e s).contDiffAt.of_le (by norm_num))).laplacian_sub
      (S.smooth_v x hx.1)
    change Laplacian.laplacian (fun y => S.v (planeReflection e s y) - S.v y) x = _ at hc
    rw [hc]
    simp only [Function.comp_def, planeReflection_laplacian]
    have hr := Real.rpow_le_rpow (S.positive_u x hx.1).le (horder x hx).1 hq
    linarith [S.equation_v x hx.1, S.equation_v _ (hreflect hx)]
  exact fun x hx => ⟨strict_disk_difference hu S.smooth_u S.positive_u S.boundary_u he hs
    (fun y hy => (horder y hy).1) hlu x hx,
    strict_disk_difference hv S.smooth_v S.positive_v S.boundary_v he hs
      (fun y hy => (horder y hy).2) hlv x hx⟩

end PlanarPDE.DiskAllPositive
