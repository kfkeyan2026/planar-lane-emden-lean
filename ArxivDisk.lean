import DiskAllPathMassEndpoints
import DiskEndpointInnerActualPathOriginalStatement
import DiskBoundedPeakOriginalStatement
import DiskPrescribedHeightRatio

set_option autoImplicit false
noncomputable section
open Set Filter PlanarPDE DiskAllPath
open scoped Topology
namespace PlanarArxiv

/-- Proposition C.1. Functions are identified on the closed disk, the domain
    of this Dirichlet problem. The energy is the actual gradient integral. -/
theorem disk_solution (p q : ℝ) (hp : 2≤p) (hq : 2≤q) :
    ∃ S : Solution unitDisk p q,
      PlanarRadial.RadialOnDisk S.u ∧ PlanarRadial.RadialOnDisk S.v ∧
      (∀ x ∈ unitDisk.region, ∀ y ∈ unitDisk.region, ‖x‖ < ‖y‖ →
        S.u y < S.u x ∧ S.v y < S.v x) ∧
      (∀ T : Solution unitDisk p q, ∀ x ∈ closure unitDisk.region,
        S.u x = T.u x ∧ S.v x = T.v x) ∧
      LeastEnergy.IsLeastEnergy S := by
  have hp' : 1<p := by linarith
  have hq' : 1<q := by linarith
  let S := DiskRadialFamily.selectedSolution (⟨(p,q),hp',hq'⟩ : DiskRadialFamily.Exponents)
  obtain ⟨hu,hv,hm,huniq⟩ := DiskAllPositive.original_disk_all_positive_symmetry hp' hq' S
  exact ⟨S,hu,hv,hm,huniq,actual_disk_isLeastEnergy hp' hq' S⟩

/-- Proposition C.4 on the original real exponent sequence. In particular the first
    height tends to 1 on the same path on which all the second-height and source
    assertions hold. The fields of Conclusions are defined using integrals of S. -/
theorem disk_endpoint (p q : ℕ → ℝ) (hp : Tendsto p atTop atTop)
    (hq : Tendsto q atTop atTop) (hr : Tendsto (fun n => q n/p n) atTop atTop)
    (S : ∀ n, Solution unitDisk (p n) (q n)) :
    Tendsto (fun n => (S n).u 0) atTop (𝓝 1) ∧
      DiskEndpointInner.ActualPath.Conclusions p q S := by
  refine ⟨?_,DiskEndpointInner.ActualPath.original_disk_endpoint_actual_inner_real_path
    p q hp hq hr S⟩
  have hc := GeneralEndpointSource.original_general_domain_endpoint_source_coefficients
    unitDisk disk_C4_graph p q hp hq S (actual_disk_energy_limit p q hp hq S)
    diskOrigin (actual_disk_energy_concentration_germ p q hp hq S)
    (by change dist (0:Plane) 0 < 1; simp) hr
  apply hc.small_peak.congr'
  filter_upwards [hp.eventually (eventually_gt_atTop 1),hq.eventually (eventually_gt_atTop 1)]
    with n hpn hqn
  have hradius := DiskAllPositive.actual_disk_radial (S n) hpn hqn
  exact (S n).disk_peak_at_center_u hradius.1 hradius.2

end PlanarArxiv
