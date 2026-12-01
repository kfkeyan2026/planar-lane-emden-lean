import NormalizedBoundaryActualKelvin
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

/-- Extend only the representatives outside the closed disk. The original
solution, boundary data and ordinary interior equations remain identical. -/
theorem continuous_disk_representative {p q : ℝ} (S : Solution unitDisk p q) :
    ∃ T : Solution unitDisk p q, Continuous T.u ∧ Continuous T.v ∧
      EqOn T.u S.u (closure unitDisk.region) ∧
      EqOn T.v S.v (closure unitDisk.region) := by
  obtain ⟨u, hu, hueq⟩ := continuous_representative_on_closed isClosed_closure S.continuous_u
  obtain ⟨v, hv, hveq⟩ := continuous_representative_on_closed isClosed_closure S.continuous_v
  have hgu (x : Plane) (hx : x ∈ unitDisk.region) : u =ᶠ[𝓝 x] S.u := by
    filter_upwards [unitDisk.isOpen.mem_nhds hx] with y hy
    exact hueq (subset_closure hy)
  have hgv (x : Plane) (hx : x ∈ unitDisk.region) : v =ᶠ[𝓝 x] S.v := by
    filter_upwards [unitDisk.isOpen.mem_nhds hx] with y hy
    exact hveq (subset_closure hy)
  let T : Solution unitDisk p q := {
    u := u
    v := v
    continuous_u := hu.continuousOn
    continuous_v := hv.continuousOn
    smooth_u := fun x hx => (S.smooth_u x hx).congr_of_eventuallyEq (hgu x hx)
    smooth_v := fun x hx => (S.smooth_v x hx).congr_of_eventuallyEq (hgv x hx)
    positive_u := fun x hx => by rw [hueq (subset_closure hx)]; exact S.positive_u x hx
    positive_v := fun x hx => by rw [hveq (subset_closure hx)]; exact S.positive_v x hx
    boundary_u := fun x hx => by rw [hueq hx.1]; exact S.boundary_u x hx
    boundary_v := fun x hx => by rw [hveq hx.1]; exact S.boundary_v x hx
    equation_u := fun x hx => by
      rw [(laplacian_congr_nhds (hgu x hx)).eq_of_nhds, hveq (subset_closure hx)]
      exact S.equation_u x hx
    equation_v := fun x hx => by
      rw [(laplacian_congr_nhds (hgv x hx)).eq_of_nhds, hueq (subset_closure hx)]
      exact S.equation_v x hx }
  exact ⟨T, hu, hv, hueq, hveq⟩

end PlanarPDE.DiskAllPositive
