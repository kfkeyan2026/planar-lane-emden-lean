import DiskSolutionComparison
import TorsionNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter PlanarRadial InnerProductSpace DifferentialGeometry.Analysis
open scoped Topology

namespace PlanarPDE

noncomputable def diskTorsion : Torsion unitDisk where
  τ := fun x => (1-‖x‖^2)/4
  continuous := ((continuous_const.sub (continuous_norm.pow 2)).div_const 4).continuousOn
  smooth := fun x _ => (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).div_const 4
  boundary := by
    intro x hx
    have hn : ‖x‖ = 1 := by simpa [unitDisk_frontier,Metric.mem_sphere,dist_zero_right] using hx
    simp [hn]
  equation := by
    intro x _
    have heq : (fun x : Plane => (1-‖x‖^2)/4) =
        (fun _ : Plane => (1:ℝ)/4) - (1/4:ℝ) • (fun x : Plane => ‖x‖^2) := by
      ext y
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [heq]
    have hs : ContDiffAt ℝ 2 ((1/4:ℝ) • (fun x : Plane => ‖x‖^2)) x :=
      (contDiff_norm_sq ℝ).contDiffAt.const_smul (1/4:ℝ)
    rw [ContDiffAt.laplacian_sub contDiffAt_const hs]
    rw [laplacian_const,laplacian_smul (1/4:ℝ) (contDiff_norm_sq ℝ).contDiffAt,
      RadialLaplacian.laplacian_norm_sq_plane]
    norm_num

lemma diskTorsion_peak : peak unitDisk diskTorsion.τ = 1/4 := by
  obtain ⟨x,hx,heq,_⟩ := peak_attained unitDisk diskTorsion.continuous
  have h0 : (0:Plane) ∈ closure unitDisk.region := by rw [unitDisk_closure]; simp
  have hl := le_peak unitDisk diskTorsion.continuous h0
  have hnonneg := sq_nonneg ‖x‖
  change (1-‖(0:Plane)‖^2)/4 ≤ peak unitDisk diskTorsion.τ at hl
  simp only [norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),sub_zero] at hl
  apply le_antisymm _ hl
  rw [←heq]
  change (1-‖x‖^2)/4 ≤ 1/4
  linarith

theorem Solution.disk_peak_at_center_u {p q : ℝ} (s : Solution unitDisk p q)
    (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v) : peak unitDisk s.u = s.u 0 := by
  let e : Plane := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he : ‖e‖ = 1 := by simp [e]
  have h0 : (0:Plane) ∈ unitDisk.region := by change (0:Plane) ∈ Metric.ball 0 1; simp
  have hanti := s.disk_profile_antitone_u hru hrv he
  obtain ⟨x,hx,heq,_⟩ := peak_attained unitDisk s.continuous_u
  apply le_antisymm _ (le_peak unitDisk s.continuous_u (subset_closure h0))
  rw [←heq]
  by_cases hxi : x ∈ unitDisk.region
  · have hxn : ‖x‖ < 1 := by simpa [unitDisk,Metric.mem_ball,dist_zero_right] using hxi
    rw [radial_eq_rayProfile hru he hxi]
    have h := hanti (show (0:ℝ)∈Icc 0 1 by constructor <;> norm_num)
      ⟨norm_nonneg x,hxn.le⟩ (norm_nonneg x)
    simpa only [rayProfile,zero_smul] using h
  · rw [s.boundary_u x (mem_frontier_of_not_mem unitDisk hx hxi)]
    exact (s.positive_u 0 h0).le

theorem Solution.disk_peak_at_center_v {p q : ℝ} (s : Solution unitDisk p q)
    (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v) : peak unitDisk s.v = s.v 0 :=
  s.exchange.disk_peak_at_center_u hrv hru

/-- Exact central peak inequalities from the explicit disk torsion solution. -/
theorem Solution.disk_elementary_peak_upper {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v) :
    s.u 0 ≤ (s.v 0)^p/4 ∧ s.v 0 ≤ (s.u 0)^q/4 := by
  have hu := s.peak_le_torsion_u diskTorsion hp
  have hv := s.peak_le_torsion_v diskTorsion hq
  rw [diskTorsion_peak,s.disk_peak_at_center_u hru hrv,s.disk_peak_at_center_v hru hrv] at hu hv
  constructor <;> nlinarith

theorem Solution.disk_elementary_peak_lower {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 1 < p) (hq : 1 < q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v) :
    (4:ℝ)^((p+1)/(p*q-1)) ≤ s.u 0 ∧ (4:ℝ)^((q+1)/(p*q-1)) ≤ s.v 0 := by
  have h := s.torsion_peak_lower_bounds diskTorsion hp hq
  rw [diskTorsion_peak,s.disk_peak_at_center_u hru hrv,s.disk_peak_at_center_v hru hrv] at h
  have hid (a : ℝ) : (1/4:ℝ)^(-a) = (4:ℝ)^a := by
    rw [one_div,Real.inv_rpow (by norm_num),Real.rpow_neg (by norm_num),inv_inv]
  simpa only [neg_div, hid] using h

end PlanarPDE

#print axioms PlanarPDE.diskTorsion
#print axioms PlanarPDE.Solution.disk_peak_at_center_u
#print axioms PlanarPDE.Solution.disk_elementary_peak_upper
#print axioms PlanarPDE.Solution.disk_elementary_peak_lower
