import DiskBoundedPeakCriterion
import DiskBoundedPeakClosedNorm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.DiskAllPath

/-- Full original bounded-peak corollary: absolute two-sided peak constants,
the criterion on every given divergent path, and a genuine uniform closed
annulus C2 supremum norm estimate for the same actual positive solutions. -/
theorem original_disk_bounded_peak_criterion :
    (∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ p q : ℝ, 2 ≤ p → p ≤ q →
      ∀ S : Solution unitDisk p q,
      (1 < S.u 0 ∧ S.u 0 ≤ C) ∧
        c*(1+Real.log q/p) ≤ S.v 0 ∧ S.v 0 ≤ C*(1+Real.log q/p)) ∧
    (∀ p q : ℕ → ℝ, Tendsto p atTop atTop → Tendsto q atTop atTop →
      ∀ S : ∀n,Solution unitDisk (p n) (q n),
      (BddAbove (range (fun n => (S n).u 0)) ∧
        BddAbove (range (fun n => (S n).v 0))) ↔
      (fun n => Real.log (max (p n) (q n))) =O[atTop] (fun n => min (p n) (q n))) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ p q : ℝ, 2 ≤ p → 2 ≤ q → ∀ S : Solution unitDisk p q,
      ContDiffOn ℝ 2 S.u (closure unitDisk.region) ∧
      ContDiffOn ℝ 2 S.v (closure unitDisk.region) ∧
      diskClosedC2Norm S.u ρ + diskClosedC2Norm S.v ρ ≤ C/min p q) := by
  exact ⟨actual_disk_uniform_peak_bounds,
    fun p q hp hq S => actual_disk_bounded_peaks_iff p q hp hq S,
    fun _ hρ hρ1 => actual_disk_closed_exterior_C2_norm hρ hρ1.le⟩

end PlanarPDE.DiskAllPath
