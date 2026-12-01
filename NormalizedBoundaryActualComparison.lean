import NormalizedBoundaryActualTravel
import NormalizedBoundaryActualKelvin
import NormalizedBoundaryPhysicalComparison

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace EuclideanGeometry
open scoped Topology
namespace PlanarPDE.NormalizedBoundary

/-- The actual full inverted domain retains all boundary correspondences
needed by the original positive Dirichlet solution. -/
theorem CenteredInvertedBoundaryData.backward_maps {D : Domain} {x : Plane}
    (B : CenteredInvertedBoundaryData D.region x) :
    MapsTo (centeredKelvinBackward B.center B.radius)
      (centeredKelvinDomain D.region B.center B.radius) D.region ∧
    MapsTo (centeredKelvinBackward B.center B.radius)
      (closure (centeredKelvinDomain D.region B.center B.radius)) (closure D.region) ∧
    MapsTo (centeredKelvinBackward B.center B.radius)
      (frontier (centeredKelvinDomain D.region B.center B.radius)) (frontier D.region) := by
  let A := centeredKelvinDomain D.region B.center B.radius
  have hm : MapsTo (centeredKelvinBackward B.center B.radius) A D.region := by
    intro y hy
    dsimp only [A] at hy
    rw [centeredKelvinDomain_eq_preimage D.region B.center B.radius_pos.ne'] at hy
    exact hy
  have hc : ContinuousOn (centeredKelvinBackward B.center B.radius) (closure A) := by
    intro y hy
    exact (centeredKelvinBackward_continuousAt B.center B.radius
      (fun he => B.zero_outside (he ▸ hy))).continuousWithinAt
  have hcl := hm.closure_of_continuousOn hc
  refine ⟨hm,hcl,?_⟩
  intro y hy
  refine ⟨hcl hy.1,?_⟩
  rw [D.isOpen.interior_eq]
  intro hh
  have hyA : y ∈ A := by
    dsimp only [A]
    rw [centeredKelvinDomain_eq_preimage D.region B.center B.radius_pos.ne']
    exact hh
  exact hy.2 (by rw [B.open_domain.interior_eq]; exact hyA)

/-- At a fixed actual C2 boundary point, the physical comparison neighborhood
and positive-area target are chosen before every exponent and every solution.
The actual Kelvin system and its full reflection continuation are supplied
internally, using the same original solution. -/
theorem actual_boundary_local_pair_comparison (D : Domain) {x : Plane}
    (hx : x ∈ frontier D.region) (hg : C2GraphBoundaryAt D.region x) :
    ∃ U I : Set Plane, IsOpen U ∧ x ∈ U ∧ MeasurableSet I ∧ I ⊆ D.region ∧
      0 < volume.real I ∧ ∀ p q : ℝ, 2 ≤ p → 2 ≤ q → ∀ S : Solution D p q,
        ∀ z ∈ D.region ∩ U, ∀ y ∈ I, S.u z ≤ S.u y ∧ S.v z ≤ S.v y := by
  obtain ⟨B,δ,ε,hδ,_,hε,hinterval,htravel,hpoint⟩ :=
    actual_centered_reflection_travel D.isOpen D.compact hx.1 hg
  let A := centeredKelvinDomain D.region B.center B.radius
  let e := (-B.radius⁻¹) • (x-B.center)
  let E := ball e ε
  let ι := Σ p : ℝ, Σ q : ℝ, {S : Solution D p q // 2 ≤ p ∧ 2 ≤ q}
  let u : ι → Plane → ℝ := fun t => t.2.2.val.u
  let v : ι → Plane → ℝ := fun t => t.2.2.val.v
  obtain ⟨hmap,hclosure,hfrontier⟩ := B.backward_maps
  have hback : MapsTo (centeredKelvinForward B.center B.radius) D.region A :=
    fun _ hy => mem_image_of_mem _ hy
  have hzero : (0 : Plane) ∉ A := fun hy => B.zero_outside (subset_closure hy)
  have hxzero : x-B.center ≠ 0 := by
    apply norm_pos_iff.mp
    rw [B.contact_radius]
    exact B.radius_pos
  have hxlevel : ⟪e,x-B.center⟫_ℝ < -B.radius+δ/2 := by
    rw [B.direction_contact]
    linarith
  have hslevel : -B.radius+δ/2 ∈ Ioo (-B.radius) (-B.radius+δ) := by
    constructor <;> linarith
  have hcmp : ∀ t : ι, ∀ d ∈ E, ‖d‖ = 1 → ∀ s ∈ Icc (-B.radius) (-B.radius+δ),
      ∀ y ∈ reflectionCap A d s,
        u t (centeredKelvinBackward B.center B.radius y) ≤
          u t (centeredKelvinBackward B.center B.radius (planeReflection d s y)) ∧
        v t (centeredKelvinBackward B.center B.radius y) ≤
          v t (centeredKelvinBackward B.center B.radius (planeReflection d s y)) := by
    intro t d hd hdn s hs y hy
    have hgeom := htravel d hdn hd
    exact Solution.centered_kelvin_full_travel t.2.2.val
      (lt_of_lt_of_le (by norm_num) t.2.2.property.1)
      (lt_of_lt_of_le (by norm_num) t.2.2.property.2)
      B.center B.radius_pos B.open_domain
      (B.compact_closure.isBounded.subset subset_closure) B.zero_outside
      hmap hclosure hfrontier hdn hinterval.1.le hinterval.2 hgeom.1 hgeom.2
      s hs y (subset_closure hy)
  have hphysicalbase : centeredKelvinBackward B.center B.radius (x-B.center) = x := by
    have hi : inversion 0 B.radius (x-B.center) = x-B.center := by
      simpa only [dist_zero_right,B.contact_radius] using
        inversion_dist_center (0 : Plane) (x-B.center)
    change B.center + inversion 0 B.radius (x-B.center) = x
    rw [hi]
    abel
  obtain ⟨U,I,hU,hxU,hI,hID,hIpos,hcompare⟩ :=
    kelvin_reflection_family_local_sets u v B.center B.radius_pos.ne'
      B.open_domain isOpen_ball hzero hmap hback hxzero B.direction_unit
      (mem_ball_self hε) hxlevel hslevel hpoint hcmp
  refine ⟨U,I,hU,hphysicalbase ▸ hxU,hI,hID,hIpos,?_⟩
  intro p q hp hq S z hz y hy
  exact hcompare ⟨p,q,S,⟨hp,hq⟩⟩ z hz y hy

/-- Genuine domain-only boundary comparison, uniform over all exponents at
least two and all original positive classical Dirichlet solutions. A common
measurable set of positive area compares both components simultaneously. -/
theorem actual_uniform_boundary_pair_comparison (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) :
    ∃ δ γ : ℝ, 0 < δ ∧ 0 < γ ∧ 2*δ ≤ 1 ∧ ∀ p q : ℝ,
      2 ≤ p → 2 ≤ q → ∀ S : Solution D p q,
        ∀ x ∈ interiorBoundaryLayer D.region (2*δ),
          PairComparisonSetAt D.region S.u S.v γ x := by
  let ι := Σ p : ℝ, Σ q : ℝ, {S : Solution D p q // 2 ≤ p ∧ 2 ≤ q}
  let u : ι → Plane → ℝ := fun t => t.2.2.val.u
  let v : ι → Plane → ℝ := fun t => t.2.2.val.v
  have hlocal : ∀ x ∈ frontier D.region,
      ∃ U I : Set Plane, IsOpen U ∧ x ∈ U ∧ MeasurableSet I ∧ I ⊆ D.region ∧
        0 < volume.real I ∧ ∀ t : ι, ∀ z ∈ D.region ∩ U, ∀ y ∈ I,
          u t z ≤ u t y ∧ v t z ≤ v t y := by
    intro x hx
    obtain ⟨U,I,hU,hxU,hI,hID,hIpos,hcompare⟩ :=
      actual_boundary_local_pair_comparison D hx (hg x hx)
    exact ⟨U,I,hU,hxU,hI,hID,hIpos,fun t =>
      hcompare t.1 t.2.1 t.2.2.property.1 t.2.2.property.2 t.2.2.val⟩
  obtain ⟨δ,γ,hδ,hγ,hd1,hcompare⟩ := uniform_pair_comparison_from_local_sets D u v hlocal
  exact ⟨δ,γ,hδ,hγ,hd1,fun p q hp hq S => hcompare ⟨p,q,S,⟨hp,hq⟩⟩⟩

end PlanarPDE.NormalizedBoundary
