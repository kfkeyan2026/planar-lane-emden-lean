import PaperC2HolderChart

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace PlanarArxiv.BoundaryGeometry

theorem HolderGerm.of_exponent_le {α β : ℝ≥0} (hβα : β ≤ α)
    {f : ℝ → ℝ} {c : ℝ} (hf : HolderGerm α f c) : HolderGerm β f c := by
  obtain ⟨r,hr,K,hK⟩ := hf.exists_closedBall
  obtain ⟨J,hJ⟩ := HolderOnWith.exists_holderOnWith_of_le
    (show ∃ K, HolderOnWith K α f (closedBall c r) from ⟨K,hK⟩)
    hβα isBounded_closedBall
  exact ⟨closedBall c r,closedBall_mem_nhds c hr,J,hJ⟩

namespace HolderGeometry
theorem C2alphaGraphBoundaryAt.of_exponent_le {α β : ℝ≥0} (hβα : β ≤ α)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (h : C2alphaGraphBoundaryAt α Ω x) : C2alphaGraphBoundaryAt β Ω x := by
  obtain ⟨e,a,ψ,I,W,c,hW,hI,hψ,hc,hb,he,hd,hH⟩ := h
  exact ⟨e,a,ψ,I,W,c,hW,hI,hψ,hc,hb,he,hd,hH.of_exponent_le hβα⟩
end HolderGeometry
end PlanarArxiv.BoundaryGeometry
