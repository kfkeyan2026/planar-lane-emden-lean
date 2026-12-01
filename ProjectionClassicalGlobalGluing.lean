import ProjectionClassicalInteriorPatch

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open RadialPower.ProjectionBoundaryGeometry
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Literal finite-C4 graph geometry at a boundary point in arbitrary
orthogonal coordinates. This definition contains no PDE regularity estimate. -/
def C4GraphBoundaryAt (Ω : Set V) (x : V) : Prop :=
  ∃ (e : V ≃ₗᵢ[ℝ] V) (a : V) (ψ : ℝ → ℝ) (I : Set ℝ) (W : Set V) (c : ℝ),
    IsOpen W ∧ IsOpen I ∧ ContDiffOn ℝ 4 ψ I ∧ c ∈ I ∧
    euclideanGraphLift ψ (coordinatesToPlane (c,0)) ∈ W ∧
    Rigid.chart e a (euclideanGraphLift ψ (coordinatesToPlane (c,0))) = x ∧
    ∀ y ∈ W, Rigid.chart e a y ∈ Ω ↔ ψ (y 0) < y 1

/-- The genuine interior and arbitrary oriented boundary results supply
classical patches at every point of the closed original domain. -/
theorem finite_C4_classical_patch_at {Ω : Set V} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {x : V} (hx : x ∈ closure Ω) :
    ∃ U : Set V, IsOpen U ∧ x ∈ U ∧
      ∀ f P : V → ℝ, ContDiff ℝ 2 f → ProjectionWeak.IsH01Poisson Ω f P →
        ∃ v : V → ℝ, Continuous v ∧ ContDiffOn ℝ 2 v (closure Ω ∩ U) ∧
          (v =ᵐ[volume.restrict (Ω ∩ U)] P) ∧ EqOn v (fun _ => 0) (frontier Ω ∩ U) := by
  by_cases hxi : x ∈ Ω
  · obtain ⟨U,hU,hxU,_,hrep⟩ := original_interior_classical_patch hΩ hΩb hxi
    exact ⟨U,hU,hxU,hrep⟩
  · have hxb : x ∈ frontier Ω := by
      rw [frontier,hΩ.interior_eq]
      exact ⟨hx,hxi⟩
    obtain ⟨e,a,ψ,I,W,c,hW,hI,hψ,hc,hbase,he,hdom⟩ := hgraph x hxb
    obtain ⟨U,hU,hxU,_,hrep⟩ := finite_C4_original_boundary_classical_patch e a
      hΩ hΩb hW hI hψ hc hbase hdom
    exact ⟨U,hU,he ▸ hxU,hrep⟩

/-- Genuine global C2 and pointwise zero boundary values for the original
all-H01 Poisson solution on any bounded open finite-C4 graph domain.
Compatibility is obtained from a.e. equality to the actual solution, and a
finite subcover preserves actual within-jets. No classical solution is input. -/
theorem finite_C4_closed_domain_classical {Ω : Set V} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {f P : V → ℝ} (hf : ContDiff ℝ 2 f) (hP : ProjectionWeak.IsH01Poisson Ω f P) :
    ∃ v : V → ℝ, ContDiffOn ℝ 2 v (closure Ω) ∧
      (v =ᵐ[volume.restrict Ω] P) ∧ EqOn v (fun _ => 0) (frontier Ω) := by
  classical
  let A := {x : V // x ∈ closure Ω}
  have hpatch (x : A) := finite_C4_classical_patch_at hΩ hΩb hgraph x.property
  choose U hU hxU hrep using hpatch
  have hcover : closure Ω ⊆ ⋃ i : A, U i := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩
  choose v hv hcn hae hz using (fun i : A => hrep i f P hf hP)
  obtain ⟨t,ht,g,hg,hga,he,_⟩ := exists_finite_same_jet_gluing hΩ hΩb.isCompact_closure
    U hU hcover v hv hae hcn
  refine ⟨g,hg,hga,?_⟩
  intro x hx
  have hxc : x ∈ closure Ω := frontier_subset_closure hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hxc)
  obtain ⟨hit,hxi⟩ := mem_iUnion.mp hi
  exact (he i hit ⟨hxc,hxi⟩).trans (hz i ⟨hx,hxi⟩)

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
