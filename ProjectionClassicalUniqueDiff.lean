import ProjectionClassicalGlobalGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open RadialPower.ProjectionBoundaryGeometry
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Actual uniqueness of all within derivatives on the closed finite-C4
domain follows from its genuine local graph geometry. -/
theorem finite_C4_uniqueDiffOn_closure {Ω : Set V} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C4GraphBoundaryAt Ω x) : UniqueDiffOn ℝ (closure Ω) := by
  intro x hx
  by_cases hi : x∈Ω
  · exact (hΩ.uniqueDiffOn x hi).mono subset_closure
  · have hb : x∈frontier Ω := by simpa only [frontier,hΩ.interior_eq,mem_sdiff] using And.intro hx hi
    obtain ⟨e,a,ψ,I,W,c,hW,hI,hψ,hc,hbase,he,hdom⟩ := hgraph x hb
    obtain ⟨U,_,hU,huniq,_⟩ := finite_C4_original_boundary_classical_patch e a
      hΩ hΩb hW hI hψ hc hbase hdom
    have hxU : x∈U := he ▸ hU
    exact (huniq x ⟨hx,hxU⟩).mono inter_subset_left

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
