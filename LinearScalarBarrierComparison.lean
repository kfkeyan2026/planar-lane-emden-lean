import PlaneLogBarrier
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set Filter InnerProductSpace
open scoped Topology ContDiff

namespace RadialPower.ProjectedLinear

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem scalar_barrier_comparison {D : Set E} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {u B Q : E → ℝ}
    (hu : ContinuousOn u (closure D)) (hB : ContinuousOn B (closure D))
    (hu2 : ∀ x ∈ D, ContDiffAt ℝ 2 u x)
    (hB2 : ∀ x ∈ D, ContDiffAt ℝ 2 B x)
    (hBp : ∀ x ∈ closure D, 0 < B x)
    (hSup : ∀ x ∈ D, 0 < -Laplacian.laplacian B x-Q x*B x)
    (hSub : ∀ x ∈ D, -Laplacian.laplacian u x-Q x*u x ≤ 0)
    (hboundary : ∀ x ∈ frontier D, u x ≤ 0) :
    ∀ x ∈ closure D, u x ≤ 0 := by
  intro x hx
  by_contra hux
  have huxpos : 0 < u x := lt_of_not_ge hux
  have hratio : ContinuousOn (fun z => u z / B z) (closure D) :=
    hu.div hB (fun z hz => ne_of_gt (hBp z hz))
  obtain ⟨y, hy, hmax⟩ :=
    hratio.upperSemicontinuousOn.exists_isMaxOn ⟨x, hx⟩ hDb.isCompact_closure
  let t : ℝ := u y / B y
  have ht : 0 < t := by
    have hxratio : 0 < u x / B x := div_pos huxpos (hBp x hx)
    exact lt_of_lt_of_le hxratio (hmax hx)
  have huy : u y = t * B y := by
    dsimp [t]
    exact (div_mul_cancel₀ (u y) (ne_of_gt (hBp y hy))).symm
  have hyD : y ∈ D := by
    by_contra hyD
    have hyfront : y ∈ frontier D := by
      change y ∈ closure D \ interior D
      rw [hD.interior_eq]
      exact ⟨hy, hyD⟩
    have huypos : 0 < u y := by
      rw [huy]
      exact mul_pos ht (hBp y hy)
    exact (not_lt_of_ge (hboundary y hyfront)) huypos
  have hwzero : u y - t * B y = 0 := by
    rw [huy]
    ring
  have hwmax : IsMaxOn (fun z => u z - t * B z) (closure D) y := by
    intro z hz
    have hzratio : u z / B z ≤ t := hmax hz
    have hzle : u z ≤ t * B z :=
      (div_le_iff₀ (hBp z hz)).mp hzratio
    change u z - t * B z ≤ u y - t * B y
    rw [hwzero]
    exact sub_nonpos.mpr hzle
  have hwlocal : IsLocalMax (fun z => u z - t * B z) y :=
    hwmax.isLocalMax
      (mem_of_superset (hD.mem_nhds hyD) subset_closure)
  have htB2 : ContDiffAt ℝ 2 (fun z => t * B z) y :=
    contDiffAt_const.mul (hB2 y hyD)
  have hw2 : ContDiffAt ℝ 2 (fun z => u z - t * B z) y :=
    (hu2 y hyD).sub htB2
  have hwlap :
      Laplacian.laplacian (fun z => u z - t * B z) y ≤ 0 :=
    DifferentialGeometry.Analysis.laplacian_nonpos_of_localMax hw2 hwlocal
  have hscale :
      Laplacian.laplacian (fun z => t * B z) y =
        t * Laplacian.laplacian B y :=
    laplacian_smul t (hB2 y hyD)
  have hlin :
      Laplacian.laplacian (fun z => u z - t * B z) y =
        Laplacian.laplacian u y - t * Laplacian.laplacian B y := by
    change Laplacian.laplacian (u - (fun z => t * B z)) y = _
    rw [(hu2 y hyD).laplacian_sub htB2, hscale]
  have hid :
      -Laplacian.laplacian (fun z => u z - t * B z) y =
        (-Laplacian.laplacian u y - Q y * u y) -
          t * (-Laplacian.laplacian B y - Q y * B y) := by
    rw [hlin, huy]
    ring
  have hstrict :
      0 < t * (-Laplacian.laplacian B y - Q y * B y) :=
    mul_pos ht (hSup y hyD)
  have hsub := hSub y hyD
  linarith

end RadialPower.ProjectedLinear
