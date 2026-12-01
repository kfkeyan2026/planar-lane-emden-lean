import LinearSobolevFiniteCover

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology BigOperators ENNReal
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Compactness of the actual closure selects finitely many physical patches;
the Sobolev gluing theorem then constructs the global weak Hessian. -/
theorem MemW2.of_local_on_compact_closure {Ω:Set E} (hΩ:IsOpen Ω)
    (hc:IsCompact (closure Ω)) {f:E→ℝ}
    (hf:∀x∈closure Ω,∃U:Set E,IsOpen U ∧ x∈U ∧ MemW2 f (Ω∩U)) : MemW2 f Ω := by
  classical
  choose U hU hxU hreg using (fun x:closure Ω=>hf x x.property)
  have hcover:closure Ω⊆⋃x:closure Ω,U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩
  obtain ⟨s,hs⟩:=hc.elim_finite_subcover U hU hcover
  apply MemW2.finite_open_cover hΩ (fun i:s=>U i.val)
    (fun i=>hU i.val) _ (fun i=>hreg i.val)
  intro x hx
  obtain ⟨i,hi⟩:=mem_iUnion.mp (hs (subset_closure hx))
  obtain ⟨his,hxi⟩:=mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨⟨i,his⟩,hxi⟩

end RadialPower.ProjectionBoundaryRegularity
