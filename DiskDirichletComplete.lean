import DiskDirichletC2Continuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace DiskRadialFamily

theorem selected_disk_properties (z : Exponents) :
    (∀ x y, ‖x‖=‖y‖ → selectedPlaneU z x=selectedPlaneU z y ∧ selectedPlaneV z x=selectedPlaneV z y) ∧
    (∀ x : RadialLaplacian.Plane, ‖x‖<1 →
      0 < selectedPlaneU z x ∧ 0 < selectedPlaneV z x ∧
      -Laplacian.laplacian (selectedPlaneU z) x=(selectedPlaneV z x)^(exponentP z) ∧
      -Laplacian.laplacian (selectedPlaneV z) x=(selectedPlaneU z x)^(exponentQ z)) ∧
    (∀ x : RadialLaplacian.Plane, ‖x‖=1 → selectedPlaneU z x=0 ∧ selectedPlaneV z x=0) ∧
    (∀ x y : RadialLaplacian.Plane, ‖x‖<‖y‖ → selectedPlaneU z y<selectedPlaneU z x ∧ selectedPlaneV z y<selectedPlaneV z x) := by
  have hspec := selected_radius_spec z
  have hA : 0 < selectedAmplitudeU z := Real.rpow_pos_of_pos hspec.1 _
  have hB : 0 < selectedAmplitudeV z := Real.rpow_pos_of_pos hspec.1 _
  have hbalance := scaling_power_balances (p:=exponentP z) (q:=exponentQ z) z.2.1 z.2.2 hspec.1
  have he := selected_equations z
  have hs := selected_initial_slopes z
  obtain ⟨⟨M,hM⟩,⟨N,hN⟩⟩ := selected_source_remainders z
  refine ⟨?_,?_,?_,?_⟩
  · intro x y hxy
    exact ⟨congrArg (selectedProfileU z) hxy,congrArg (selectedProfileV z) hxy⟩
  · intro x hx
    have hr : selectedRadius z*‖x‖ ∈ Ico 0 (selectedRadius z) :=
      ⟨mul_nonneg hspec.1.le (norm_nonneg _),by nlinarith [hspec.1]⟩
    have hu := (hspec.2.2.2.1 _ hr).1
    have hv := (hspec.2.2.2.1 _ hr).2
    refine ⟨mul_pos hA hu,mul_pos hB hv,?_,?_⟩
    · have hl := he.1.radial_laplacian hs.1 hM x
      change Laplacian.laplacian (selectedPlaneU z) x=selectedSourceU z ‖x‖ at hl
      rw [hl]
      dsimp [selectedSourceU,selectedPlaneV,selectedProfileV]
      rw [Real.mul_rpow hB.le hv.le]
      change -(selectedRadius z^(scalingAlpha (exponentP z) (exponentQ z))*(selectedRadius z)^2 *
        -positivePower (exponentP z) ((shooting z (selectedParameter z)).v (selectedRadius z*‖x‖))) = _
      rw [hbalance.1,positivePower,max_eq_left hv.le]
      dsimp only [selectedAmplitudeV]
      ring
    · have hl := he.2.radial_laplacian hs.2 hN x
      change Laplacian.laplacian (selectedPlaneV z) x=selectedSourceV z ‖x‖ at hl
      rw [hl]
      dsimp [selectedSourceV,selectedPlaneU,selectedProfileU]
      rw [Real.mul_rpow hA.le hu.le]
      change -(selectedRadius z^(scalingBeta (exponentP z) (exponentQ z))*(selectedRadius z)^2 *
        -positivePower (exponentQ z) ((shooting z (selectedParameter z)).u (selectedRadius z*‖x‖))) = _
      rw [hbalance.2,positivePower,max_eq_left hu.le]
      dsimp only [selectedAmplitudeU]
      ring
  · intro x hx
    simp only [selectedPlaneU,selectedPlaneV,selectedProfileU,selectedProfileV,hx,mul_one,
      hspec.2.1,hspec.2.2.1,mul_zero,and_self]
  · intro x y hxy
    have hrxy := mul_lt_mul_of_pos_left hxy hspec.1
    have hrx : selectedRadius z*‖x‖ ∈ Ici 0 := mul_nonneg hspec.1.le (norm_nonneg _)
    have hry : selectedRadius z*‖y‖ ∈ Ici 0 := mul_nonneg hspec.1.le (norm_nonneg _)
    have hanti := (shooting z (selectedParameter z)).strict_and_limits (selected_parameter_pos z)
    exact ⟨mul_lt_mul_of_pos_left (hanti.1 hrx hry hrxy) hA,
      mul_lt_mul_of_pos_left (hanti.2.1 hrx hry hrxy) hB⟩

/-- The selected actual solution family, constructed for every exponent pair. -/
def selectedSolution (z : Exponents) : PlanarPDE.Solution PlanarPDE.unitDisk (exponentP z) (exponentQ z) where
  u := selectedPlaneU z
  v := selectedPlaneV z
  continuous_u := (selected_plane_C2 z).1.continuous.continuousOn
  continuous_v := (selected_plane_C2 z).2.continuous.continuousOn
  smooth_u := fun x _ => (selected_plane_C2 z).1.contDiffAt
  smooth_v := fun x _ => (selected_plane_C2 z).2.contDiffAt
  positive_u := fun x hx => ((selected_disk_properties z).2.1 x
    (by simpa only [PlanarPDE.unitDisk,Metric.mem_ball,dist_zero_right] using hx)).1
  positive_v := fun x hx => ((selected_disk_properties z).2.1 x
    (by simpa only [PlanarPDE.unitDisk,Metric.mem_ball,dist_zero_right] using hx)).2.1
  boundary_u := fun x hx => ((selected_disk_properties z).2.2.1 x
    (by simpa only [PlanarPDE.unitDisk_frontier,Metric.mem_sphere,dist_zero_right] using hx)).1
  boundary_v := fun x hx => ((selected_disk_properties z).2.2.1 x
    (by simpa only [PlanarPDE.unitDisk_frontier,Metric.mem_sphere,dist_zero_right] using hx)).2
  equation_u := fun x hx => ((selected_disk_properties z).2.1 x
    (by simpa only [PlanarPDE.unitDisk,Metric.mem_ball,dist_zero_right] using hx)).2.2.1
  equation_v := fun x hx => ((selected_disk_properties z).2.1 x
    (by simpa only [PlanarPDE.unitDisk,Metric.mem_ball,dist_zero_right] using hx)).2.2.2

def classicalC2Distance {p q m n : ℝ}
    (a : PlanarPDE.Solution PlanarPDE.unitDisk p q) (b : PlanarPDE.Solution PlanarPDE.unitDisk m n)
    (x : RadialLaplacian.Plane) : ℝ :=
  |b.u x-a.u x|+|b.v x-a.v x|+
    ‖fderiv ℝ b.u x-fderiv ℝ a.u x‖+‖fderiv ℝ b.v x-fderiv ℝ a.v x‖+
    ‖fderiv ℝ (fderiv ℝ b.u) x-fderiv ℝ (fderiv ℝ a.u) x‖+
    ‖fderiv ℝ (fderiv ℝ b.v) x-fderiv ℝ (fderiv ℝ a.v) x‖

/-- Full Proposition 6.1. The family solves the actual planar disk equations,
is unique among all positive classical radial solutions, decreases strictly
in radius, and varies continuously in the genuine C2 norm on the closed disk.
No global PDE hypothesis is imposed on comparison solutions. -/
theorem manuscript_disk_radial_all_exponents :
    ∃ family : ∀ z : Exponents, PlanarPDE.Solution PlanarPDE.unitDisk (exponentP z) (exponentQ z),
      (∀ z, ContDiff ℝ 2 (family z).u ∧ ContDiff ℝ 2 (family z).v ∧
        RadialOnDisk (family z).u ∧ RadialOnDisk (family z).v ∧
        (∀ x y : RadialLaplacian.Plane, ‖x‖<‖y‖ → (family z).u y<(family z).u x ∧ (family z).v y<(family z).v x) ∧
        (∀ other : PlanarPDE.Solution PlanarPDE.unitDisk (exponentP z) (exponentQ z),
          RadialOnDisk other.u → RadialOnDisk other.v →
          ∀ x ∈ closure PlanarPDE.unitDisk.region, (family z).u x=other.u x ∧ (family z).v x=other.v x)) ∧
      (∀ z₀ (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ z, dist z z₀ < δ →
        ∀ x : RadialLaplacian.Plane, ‖x‖ ≤ 1 → classicalC2Distance (family z₀) (family z) x < ε) := by
  refine ⟨selectedSolution,?_,?_⟩
  · intro z
    have hru : RadialOnDisk (selectedSolution z).u := fun x y _ _ h => (selected_disk_properties z).1 x y h |>.1
    have hrv : RadialOnDisk (selectedSolution z).v := fun x y _ _ h => (selected_disk_properties z).1 x y h |>.2
    refine ⟨(selected_plane_C2 z).1,(selected_plane_C2 z).2,hru,hrv,(selected_disk_properties z).2.2.2,?_⟩
    intro other hu hv
    exact disk_classical_radial_uniqueness (selectedSolution z) other z.2.1 z.2.2 hru hrv hu hv
  · intro z₀ ε hε
    exact selected_C2_continuity_delta z₀ hε

end DiskRadialFamily
#print axioms DiskRadialFamily.selected_disk_properties
#print axioms DiskRadialFamily.selectedSolution
#print axioms DiskRadialFamily.manuscript_disk_radial_all_exponents

