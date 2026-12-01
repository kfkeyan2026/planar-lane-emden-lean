import DiskEndpointInnerPowerIVP
import RadialC2Extension

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower
open scoped Topology
namespace DiskEndpointInner

theorem PowerSolution.source_quadratic_remainders {p q τ : ℝ} (a : PowerSolution p q τ)
    (hp : 1 < p) (hq : 1 < q) (hτ : 0 ≤ τ) :
    (∃ M,∀r≥0,|-powerSource p (a.w r)-(-powerSource p (a.w 0))| ≤ M*r^2) ∧
    (∃ N,∀r≥0,|-(τ*powerSource q (a.z r))-(-(τ*powerSource q (a.z 0)))| ≤ N*r^2) := by
  obtain ⟨L,hL,hLip⟩ := powerSource_lipschitz_below hp 0
  obtain ⟨D,hD,hDip⟩ := powerSource_lipschitz_below hq 0
  refine ⟨⟨L*τ/4,?_⟩,⟨τ*D/4,?_⟩⟩
  · intro r hr
    have hh := a.quadratic_bounds (zero_lt_one.trans hp) (zero_lt_one.trans hq) hτ hr
    have hl := hLip (a.w r) hh.2.2.2 (a.w 0) (by rw [a.initial_w])
    rw [a.initial_w,sub_zero,abs_of_nonpos hh.2.2.2] at hl
    rw [neg_sub_neg,abs_sub_comm,a.initial_w]
    have ht := mul_le_mul_of_nonneg_left hh.2.2.1 hL
    nlinarith
  · intro r hr
    have hh := a.quadratic_bounds (zero_lt_one.trans hp) (zero_lt_one.trans hq) hτ hr
    have hl := hDip (a.z r) hh.2.1 (a.z 0) (by rw [a.initial_z])
    rw [a.initial_z,sub_zero,abs_of_nonpos hh.2.1] at hl
    rw [neg_sub_neg,abs_sub_comm,←mul_sub,abs_mul,abs_of_nonneg hτ,a.initial_z]
    have htl := mul_le_mul_of_nonneg_left hl hτ
    have ht := mul_le_mul_of_nonneg_left hh.1 (mul_nonneg hτ hD)
    nlinarith

theorem PowerSolution.planar_contDiff_two {p q τ : ℝ} (a : PowerSolution p q τ)
    (hp : 1 < p) (hq : 1 < q) (hτ : 0 ≤ τ) :
    ContDiff ℝ 2 (fun x : RadialLaplacian.Plane => a.z ‖x‖) ∧
    ContDiff ℝ 2 (fun x : RadialLaplacian.Plane => a.w ‖x‖) := by
  obtain ⟨⟨M,hM⟩,⟨N,hN⟩⟩ := a.source_quadratic_remainders hp hq hτ
  exact ⟨a.equation_z.radial_contDiff_two a.initial_dz hM,
    a.equation_w.radial_contDiff_two a.initial_dw hN⟩

theorem PowerSolution.planar_equations {p q τ : ℝ} (a : PowerSolution p q τ)
    (hp : 1 < p) (hq : 1 < q) (hτ : 0 ≤ τ) (x : RadialLaplacian.Plane) :
    -Laplacian.laplacian (fun y : RadialLaplacian.Plane => a.z ‖y‖) x = powerSource p (a.w ‖x‖) ∧
    -Laplacian.laplacian (fun y : RadialLaplacian.Plane => a.w ‖y‖) x = τ*powerSource q (a.z ‖x‖) := by
  obtain ⟨⟨M,hM⟩,⟨N,hN⟩⟩ := a.source_quadratic_remainders hp hq hτ
  have hz := a.equation_z.radial_laplacian a.initial_dz hM x
  have hw := a.equation_w.radial_laplacian a.initial_dw hN x
  constructor <;> linarith

end DiskEndpointInner
