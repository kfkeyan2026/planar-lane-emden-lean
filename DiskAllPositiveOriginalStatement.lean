import DiskAllPositiveSymmetry
import DiskDirichletComplete

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable section
open Set PlanarRadial
open scoped Topology

namespace PlanarPDE.DiskAllPositive

/-- Uniqueness in the original positive classical class, without a radiality
hypothesis or any exterior regularity condition on either solution. -/
theorem disk_all_positive_uniqueness {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (S T : Solution unitDisk p q) :
    ∀ x ∈ closure unitDisk.region, S.u x = T.u x ∧ S.v x = T.v x := by
  have hS := actual_disk_radial S hp hq
  have hT := actual_disk_radial T hp hq
  exact DiskRadialFamily.disk_classical_radial_uniqueness S T hp hq hS.1 hS.2 hT.1 hT.2

/-- Full original classical-symmetry lemma: actual radiality, strict radial
decrease, and uniqueness among all original positive classical solutions. -/
theorem original_disk_all_positive_symmetry {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (S : Solution unitDisk p q) :
    RadialOnDisk S.u ∧ RadialOnDisk S.v ∧
      (∀ x ∈ unitDisk.region, ∀ y ∈ unitDisk.region, ‖x‖ < ‖y‖ →
        S.u y < S.u x ∧ S.v y < S.v x) ∧
      (∀ T : Solution unitDisk p q, ∀ x ∈ closure unitDisk.region,
        S.u x = T.u x ∧ S.v x = T.v x) := by
  have hS := actual_disk_radial S hp hq
  obtain ⟨T,hTu,hTv,_hunique,hanti⟩ :=
    DiskRadialFamily.disk_classical_radial_exists_unique hp hq
  have heq := DiskRadialFamily.disk_classical_radial_uniqueness S T hp hq
    hS.1 hS.2 hTu hTv
  refine ⟨hS.1,hS.2,?_,disk_all_positive_uniqueness hp hq S⟩
  intro x hx y hy hxy
  rw [(heq x (subset_closure hx)).1,(heq y (subset_closure hy)).1,
    (heq x (subset_closure hx)).2,(heq y (subset_closure hy)).2]
  exact hanti x y hxy

/-- Every original positive solution is the previously constructed radial
solution on the whole closed disk, so its actual disk conclusions transfer. -/
theorem actual_solution_eq_selected {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (S : Solution unitDisk p q) :
    ∀ x ∈ closure unitDisk.region,
      S.u x = (DiskRadialFamily.selectedSolution ⟨(p,q),hp,hq⟩).u x ∧
      S.v x = (DiskRadialFamily.selectedSolution ⟨(p,q),hp,hq⟩).v x := by
  exact disk_all_positive_uniqueness hp hq S _

/-- The same all-exponent family retains its genuine closed-disk C2 parameter
continuity, with uniqueness now in the entire positive classical class. -/
theorem disk_all_positive_continuous_family :
    ∃ family : ∀ z : DiskRadialFamily.Exponents,
        Solution unitDisk (DiskRadialFamily.exponentP z) (DiskRadialFamily.exponentQ z),
      (∀ z, ContDiff ℝ 2 (family z).u ∧ ContDiff ℝ 2 (family z).v ∧
        RadialOnDisk (family z).u ∧ RadialOnDisk (family z).v ∧
        (∀ x ∈ unitDisk.region, ∀ y ∈ unitDisk.region, ‖x‖ < ‖y‖ →
          (family z).u y < (family z).u x ∧ (family z).v y < (family z).v x) ∧
        (∀ other : Solution unitDisk (DiskRadialFamily.exponentP z) (DiskRadialFamily.exponentQ z),
          ∀ x ∈ closure unitDisk.region,
            (family z).u x = other.u x ∧ (family z).v x = other.v x)) ∧
      (∀ z₀ (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ z, dist z z₀ < δ →
        ∀ x : Plane, ‖x‖ ≤ 1 →
          DiskRadialFamily.classicalC2Distance (family z₀) (family z) x < ε) := by
  obtain ⟨family,hfamily,hcont⟩ := DiskRadialFamily.manuscript_disk_radial_all_exponents
  refine ⟨family,?_,hcont⟩
  intro z
  have hh := hfamily z
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,
    fun x _ y _ hxy => hh.2.2.2.2.1 x y hxy,
    fun other => disk_all_positive_uniqueness z.property.1 z.property.2 (family z) other⟩

end PlanarPDE.DiskAllPositive
