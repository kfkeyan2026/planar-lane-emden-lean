import DiskDirichletNormalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace DiskRadialFamily

theorem DiskProfile.normalization_unique {p q : ℝ} (a b : DiskProfile p q)
    (hp : 1 < p) (hq : 1 < q) :
    a.normalizationParameter=b.normalizationParameter ∧ a.normalizationScale=b.normalizationScale := by
  let family := fun s => globalSolution p q s hp hq
  obtain ⟨s,hs,R,hR,_hu,_hv,_hpos,hunique⟩ := simultaneous_zero_exists_unique family hp hq
  have ha := a.normalization_spec hp hq
  have hb := b.normalization_spec hp hq
  have haz := a.normalized_common_zero family hp hq
  have hbz := b.normalized_common_zero family hp hq
  have hea := hunique _ ha.2.1 _ (one_div_pos.mpr ha.1) haz.1 haz.2
  have heb := hunique _ hb.2.1 _ (one_div_pos.mpr hb.1) hbz.1 hbz.2
  refine ⟨hea.1.trans heb.1.symm,?_⟩
  have hh := hea.2.trans heb.2.symm
  exact inv_injective (by simpa only [one_div] using hh)

theorem DiskProfile.unique {p q : ℝ} (a b : DiskProfile p q)
    (hp : 1 < p) (hq : 1 < q) :
    ∀ r ∈ Icc 0 1, a.u r=b.u r ∧ a.v r=b.v r := by
  have he := a.normalization_unique b hp hq
  have ht := (a.normalization_spec hp hq).1
  let family := fun s => globalSolution p q s hp hq
  intro r hr
  by_cases hr1 : r=1
  · simp [hr1,a.boundary_u,b.boundary_u,a.boundary_v,b.boundary_v]
  have hrlt : r < 1 := lt_of_le_of_ne hr.2 hr1
  have hρ : r/a.normalizationScale ∈ Ico 0 (1/a.normalizationScale) :=
    ⟨div_nonneg hr.1 ht.le,div_lt_div_of_pos_right hrlt ht⟩
  have ha := a.normalized_matches family hp hq hρ
  have hb := b.normalized_matches family hp hq (r:=r/a.normalizationScale) (by rwa [←he.2])
  rw [←he.1,←he.2] at hb
  have hcancel : a.normalizationScale*(r/a.normalizationScale)=r := by field_simp
  rw [hcancel] at ha hb
  have hA : a.normalizationScale^(scalingAlpha p q) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have hB : a.normalizationScale^(scalingBeta p q) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  exact ⟨mul_left_cancel₀ hA (ha.1.symm.trans hb.1),mul_left_cancel₀ hB (ha.2.symm.trans hb.2)⟩

/-- Uniqueness in the original local classical PDE class, with no equation,
regularity, or sign condition on the complement of the disk. -/
theorem disk_classical_radial_uniqueness {p q : ℝ}
    (a b : PlanarPDE.Solution PlanarPDE.unitDisk p q) (hp : 1 < p) (hq : 1 < q)
    (hau : RadialOnDisk a.u) (hav : RadialOnDisk a.v)
    (hbu : RadialOnDisk b.u) (hbv : RadialOnDisk b.v) :
    ∀ x ∈ closure PlanarPDE.unitDisk.region, a.u x=b.u x ∧ a.v x=b.v x := by
  let e : PlanarRadial.Plane := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he : ‖e‖=1 := by simp [e]
  have hh := (profileOfPlanar a hau hav he).unique (profileOfPlanar b hbu hbv he) hp hq
  intro x hx
  by_cases hint : x ∈ PlanarPDE.unitDisk.region
  · have hnorm : ‖x‖<1 := by simpa only [PlanarPDE.unitDisk,Metric.mem_ball,dist_zero_right] using hint
    have h := hh ‖x‖ ⟨norm_nonneg _,hnorm.le⟩
    change rayProfile a.u e ‖x‖=rayProfile b.u e ‖x‖ ∧ rayProfile a.v e ‖x‖=rayProfile b.v e ‖x‖ at h
    rw [←radial_eq_rayProfile hau he hint,←radial_eq_rayProfile hbu he hint,
      ←radial_eq_rayProfile hav he hint,←radial_eq_rayProfile hbv he hint] at h
    exact h
  · have hf := PlanarPDE.mem_frontier_of_not_mem PlanarPDE.unitDisk hx hint
    simp only [a.boundary_u x hf,b.boundary_u x hf,a.boundary_v x hf,b.boundary_v x hf,and_self]

/-- The existence and uniqueness portion of Proposition 6.1, using the same
local classical PDE solution class as the paper's earlier disk results. -/
theorem disk_classical_radial_exists_unique {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    ∃ sol : PlanarPDE.Solution PlanarPDE.unitDisk p q,
      RadialOnDisk sol.u ∧ RadialOnDisk sol.v ∧
      (∀ other : PlanarPDE.Solution PlanarPDE.unitDisk p q,
        RadialOnDisk other.u → RadialOnDisk other.v →
        ∀ x ∈ closure PlanarPDE.unitDisk.region, sol.u x=other.u x ∧ sol.v x=other.v x) ∧
      (∀ x y, ‖x‖<‖y‖ → sol.u y<sol.u x ∧ sol.v y<sol.v x) := by
  obtain ⟨U,V,hUc,hVc,hrad,hPDE,hbd,hanti⟩ := disk_positive_radial_existence hp hq
  let sol : PlanarPDE.Solution PlanarPDE.unitDisk p q := {
    u := U
    v := V
    continuous_u := hUc.continuous.continuousOn
    continuous_v := hVc.continuous.continuousOn
    smooth_u := fun x _ => hUc.contDiffAt
    smooth_v := fun x _ => hVc.contDiffAt
    positive_u := fun x hx => (hPDE x (by simpa only [PlanarPDE.unitDisk,Metric.mem_ball,dist_zero_right] using hx)).1
    positive_v := fun x hx => (hPDE x (by simpa only [PlanarPDE.unitDisk,Metric.mem_ball,dist_zero_right] using hx)).2.1
    boundary_u := fun x hx => (hbd x (by simpa only [PlanarPDE.unitDisk_frontier,Metric.mem_sphere,dist_zero_right] using hx)).1
    boundary_v := fun x hx => (hbd x (by simpa only [PlanarPDE.unitDisk_frontier,Metric.mem_sphere,dist_zero_right] using hx)).2
    equation_u := fun x hx => (hPDE x (by simpa only [PlanarPDE.unitDisk,Metric.mem_ball,dist_zero_right] using hx)).2.2.1
    equation_v := fun x hx => (hPDE x (by simpa only [PlanarPDE.unitDisk,Metric.mem_ball,dist_zero_right] using hx)).2.2.2 }
  have hru : RadialOnDisk sol.u := fun x y _ _ h => (hrad x y h).1
  have hrv : RadialOnDisk sol.v := fun x y _ _ h => (hrad x y h).2
  exact ⟨sol,hru,hrv,fun other hu hv => disk_classical_radial_uniqueness sol other hp hq hru hrv hu hv,hanti⟩

end DiskRadialFamily
#print axioms DiskRadialFamily.DiskProfile.normalization_unique
#print axioms DiskRadialFamily.DiskProfile.unique
#print axioms DiskRadialFamily.disk_classical_radial_uniqueness
#print axioms DiskRadialFamily.disk_classical_radial_exists_unique

