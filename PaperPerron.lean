import NormalizedBoundaryExteriorBall
import LinearPhysicalDiskChart
import PDELibNextR7.Bubble.MovingProjection

set_option autoImplicit false
noncomputable section
open Set Metric Filter InnerProductSpace
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear
open PDELib.Elliptic.DomainPerron
open scoped Topology ContDiff
namespace PlanarArxiv.Perron
private abbrev J := complexPlaneIsometry
local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- The C² charts used in the manuscript supply R56's exterior disks,
    in complex coordinates. Their radii may depend on the boundary point. -/
theorem exterior_disks {Ω : Set P} (ho : IsOpen Ω)
    (hg : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x) :
    ∀ p∈frontier (J ⁻¹' Ω), ∃ c : ℂ, ∃ r : ℝ,
      0<r ∧ Disjoint (ball c r) (J ⁻¹' Ω) ∧ ‖p-c‖=r := by
  intro p hp
  have hx : J p ∈ frontier Ω := by
    change p ∈ J.toHomeomorph ⁻¹' frontier Ω
    rw [J.toHomeomorph.preimage_frontier]
    exact hp
  obtain ⟨b,hr,hs⟩ := (hg _ hx).strict_exterior_ball
  refine ⟨J.symm b,dist (J p) b,hr,disjoint_left.mpr ?_,?_⟩
  · intro z hz hΩ
    have hne : J z ≠ J p := by
      intro he
      change J z ∈ Ω at hΩ
      have hin : J p ∈ interior Ω := by rwa [ho.interior_eq,←he]
      exact hx.2 hin
    have ht := hs (J z) (subset_closure hΩ) hne
    have he : dist z (J.symm b) = dist (J z) b := by
      rw [←J.isometry.dist_eq z (J.symm b),J.apply_symm_apply]
    exact (not_lt_of_ge ht.le) (he ▸ mem_ball.mp hz)
  · rw [←dist_eq_norm,←J.isometry.dist_eq p (J.symm b),J.apply_symm_apply]

def domain (D : PlanarPDE.Domain) (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x) :
    PDELibNextR7.MovingProjection.Domain where
  region := J ⁻¹' D.region
  isOpen := D.isOpen.preimage J.continuous
  compact := by
    change IsCompact (closure (J.toHomeomorph ⁻¹' D.region))
    rw [←J.toHomeomorph.preimage_closure]
    exact J.toHomeomorph.isCompact_preimage.mpr D.compact
  regular := by
    intro p hp
    obtain ⟨c,r,hr,hd,he⟩ := exterior_disks D.isOpen hg p hp
    obtain ⟨a,ha,hs,hstrict⟩ := strict_exterior_ball hr hd he
    exact ⟨_,exterior_disk_barrier (half_pos hr) hs ha
      (fun z hz hne=>hstrict z (frontier_subset_closure hz) hne)⟩

/-- For arbitrary continuous physical boundary data, R56's Perron envelope
    gives a classical interior harmonic extension on the C² domain. -/
theorem harmonic_extension (D : PlanarPDE.Domain)
    (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {g : P→ℝ} (hc : ContinuousOn g (frontier D.region)) :
    ∃ h : P→ℝ, ContinuousOn h (closure D.region) ∧ EqOn h g (frontier D.region) ∧
      (∀x∈D.region, ContDiffAt ℝ 2 h x ∧ Laplacian.laplacian h x=0) := by
  let A := domain D hg
  have hfront : frontier A.region = J ⁻¹' frontier D.region :=
    (J.toHomeomorph.preimage_frontier D.region).symm
  have hcl : closure A.region = J ⁻¹' closure D.region :=
    (J.toHomeomorph.preimage_closure D.region).symm
  have hc' : ContinuousOn (g ∘ J) (frontier A.region) :=
    hc.comp J.continuous.continuousOn (fun z hz=>by rw [hfront] at hz; exact hz)
  let H := PDELibNextR7.MovingProjection.lift A (g ∘ J)
  have hH := PDELibNextR7.MovingProjection.lift_spec A hc'
  refine ⟨H ∘ J.symm,hH.1.2.comp J.symm.continuous.continuousOn ?_,?_,?_⟩
  · intro x hx
    rw [hcl]
    change J (J.symm x) ∈ closure D.region
    simpa only [J.apply_symm_apply] using hx
  · intro x hx
    have hm : J.symm x ∈ frontier A.region := by
      rw [hfront]
      change J (J.symm x) ∈ frontier D.region
      simpa only [J.apply_symm_apply] using hx
    simpa only [Function.comp_apply,J.apply_symm_apply,H] using hH.2 hm
  · intro x hx
    have hm : J.symm x ∈ A.region := by
      change J (J.symm x) ∈ D.region
      simpa only [J.apply_symm_apply] using hx
    have hh := hH.1.1 _ hm
    refine ⟨hh.1.comp x J.symm.toContinuousLinearEquiv.contDiff.contDiffAt,?_⟩
    exact (J.symm.laplacian_comp H x).trans hh.2.self_of_nhds

end PlanarArxiv.Perron
