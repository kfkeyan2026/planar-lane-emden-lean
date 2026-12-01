import DiskEndpointInnerFlux
import DiskAllPathMassEndpoints
import DiskPolarIntegral
import DiskTorsion

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner

/-- The two literal planar source integrals have the radial normalization
used by the central scaling, on the same canonical positive solution. -/
theorem selected_plane_source_masses (z : Exponents) :
    (∫x in PlanarPDE.unitDisk.region,((selectedSolution z).v x)^(exponentP z)) =
      2*Real.pi*physicalMassA z ∧
    (∫x in PlanarPDE.unitDisk.region,((selectedSolution z).u x)^(exponentQ z)) =
      2*Real.pi*physicalMassB z := by
  constructor
  · exact PlanarPDE.disk_integral_norm
      (fun r => (selectedProfileV z r)^(exponentP z)) (by norm_num)
  · exact PlanarPDE.disk_integral_norm
      (fun r => (selectedProfileU z r)^(exponentQ z)) (by norm_num)

theorem selected_actual_peaks (z : Exponents) :
    PlanarPDE.peak PlanarPDE.unitDisk (selectedSolution z).u = centerM z ∧
    PlanarPDE.peak PlanarPDE.unitDisk (selectedSolution z).v = centerN z := by
  have hr := PlanarPDE.DiskAllPositive.actual_disk_radial (selectedSolution z) z.2.1 z.2.2
  constructor
  · simpa only [selectedSolution,selectedPlaneU,norm_zero,centerM] using
      (selectedSolution z).disk_peak_at_center_u hr.1 hr.2
  · simpa only [selectedSolution,selectedPlaneV,norm_zero,centerN] using
      (selectedSolution z).disk_peak_at_center_v hr.1 hr.2

/-- Actual endpoint inputs on an arbitrary canonical exponent path.
Energy and concentration are supplied internally from the disk theorems;
neither an upper bound on the second peak nor a choice of subsequence is used. -/
theorem actual_central_endpoint_inputs (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop) :
    Tendsto (fun n => centerM (z n)) atTop (𝓝 1) ∧
    Tendsto (fun n => exponentP (z n)*physicalMassA (z n)) atTop (𝓝 2) ∧
    Tendsto (fun n => exponentP (z n)*physicalMassB (z n)) atTop (𝓝 (2*Real.exp 1)) ∧
    ((Real.exp 1:ℝ):EReal) ≤ liminf (fun n => (centerN (z n):EReal)) atTop := by
  let p := fun n => exponentP (z n)
  let q := fun n => exponentQ (z n)
  let S := fun n => selectedSolution (z n)
  have hc := PlanarPDE.GeneralEndpointSource.original_general_domain_endpoint_source_coefficients
    PlanarPDE.unitDisk PlanarPDE.DiskAllPath.disk_C4_graph p q hp hq S
    (PlanarPDE.DiskAllPath.actual_disk_energy_limit p q hp hq S)
    PlanarPDE.DiskAllPath.diskOrigin
    (PlanarPDE.DiskAllPath.actual_disk_energy_concentration_germ p q hp hq S)
    (by change dist (0:PlanarPDE.Plane) 0 < 1; simp) hr
  have hM : Tendsto (fun n => centerM (z n)) atTop (𝓝 1) := by
    apply hc.small_peak.congr
    intro n
    exact (selected_actual_peaks (z n)).1
  have hN := hc.masses.large_peak
  have heq : (fun n => (PlanarPDE.peak PlanarPDE.unitDisk (S n).v:EReal)) =
      (fun n => (centerN (z n):EReal)) := by
    funext n
    exact congrArg (fun x : ℝ => (x:EReal)) (selected_actual_peaks (z n)).2
  rw [heq] at hN
  refine ⟨hM,?_,?_,hN⟩
  · have h := hc.masses.first_source.div_const (2*Real.pi)
    have hl : (4*Real.pi)/(2*Real.pi) = (2:ℝ) := by field_simp; ring
    rw [hl] at h
    apply h.congr
    intro n
    dsimp only [p,S]
    rw [(selected_plane_source_masses (z n)).1]
    field_simp
  · have h := hc.masses.second_source.div_const (2*Real.pi)
    have hl : (4*Real.pi*Real.exp 1)/(2*Real.pi) = 2*Real.exp 1 := by field_simp; ring
    rw [hl] at h
    apply h.congr
    intro n
    dsimp only [p,S]
    rw [(selected_plane_source_masses (z n)).2]
    field_simp

end DiskEndpointInner
