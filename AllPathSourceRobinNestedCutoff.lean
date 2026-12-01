import AllPathSourceRobinCutoff

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.AllPathSourceRobin
open NormalizedBoundary

/-- A compact interior set has an actual positive distance from the whole
boundary, including when the compact set is empty. -/
theorem compact_interior_boundary_separation (D : Domain) {K : Set Plane}
    (hK : IsCompact K) (hsub : K ⊆ D.region) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ε ≤ infDist x (frontier D.region) := by
  by_cases hne : K.Nonempty
  · obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hne
      (continuous_infDist_pt (frontier D.region)).continuousOn
    have hxnot : x ∉ frontier D.region := by
      rw [D.isOpen.frontier_eq]
      exact fun h => h.2 (hsub hx)
    have hd : 0 < infDist x (frontier D.region) :=
      (isClosed_frontier.notMem_iff_infDist_pos (domain_frontier_nonempty D)).mp hxnot
    exact ⟨infDist x (frontier D.region),hd,fun y hy => hmin hy⟩
  · refine ⟨1,by norm_num,?_⟩
    intro x hx
    exact False.elim (hne ⟨x,hx⟩)

/-- The old interior source support is separated from a fixed compact
boundary strip. A new cutoff equals one everywhere outside that strip,
so its residual source is supported in the very region controlled by the
old decomposition. Every choice is independent of all PDE data. -/
theorem boundary_strip_source_cutoff (D : Domain) (χ₀ : Plane → ℝ)
    (hcompact : HasCompactSupport χ₀) (hsupport : tsupport χ₀ ⊆ D.region) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ χ₁ : Plane → ℝ,
      Continuous χ₁ ∧ HasCompactSupport χ₁ ∧ tsupport χ₁ ⊆ D.region ∧
      (∀ x, 0 ≤ χ₁ x ∧ χ₁ x ≤ 1) ∧
      let K := closure D.region ∩ {x | infDist x (frontier D.region) ≤ ε}
      IsCompact K ∧ Disjoint K (tsupport χ₀) ∧
      (∀ x ∈ closure D.region, ε ≤ infDist x (frontier D.region) → χ₁ x = 1) ∧
      EqOn (fun x => 1-χ₁ x) (fun _ => 0) (D.region \ K) := by
  obtain ⟨d,hd,hsep⟩ := compact_interior_boundary_separation D hcompact hsupport
  obtain ⟨χ₁,hχ₁,hcompact₁,hsupport₁,hvalues₁,hone₁⟩ := interior_source_cutoff D (half_pos hd)
  refine ⟨d/2,half_pos hd,χ₁,hχ₁,hcompact₁,hsupport₁,hvalues₁,?_,?_,hone₁,?_⟩
  · exact D.compact.inter_right
      (isClosed_le (continuous_infDist_pt (frontier D.region)) continuous_const)
  · apply disjoint_left.mpr
    intro x hx hxχ
    have hxstrip : infDist x (frontier D.region) ≤ d/2 := hx.2
    have hxsep := hsep x hxχ
    linarith
  · intro x hx
    change 1-χ₁ x = 0
    have hd₁ : d/2 ≤ infDist x (frontier D.region) := by
      by_contra hn
      exact hx.2 ⟨subset_closure hx.1,(lt_of_not_ge hn).le⟩
    rw [hone₁ x (subset_closure hx.1) hd₁,sub_self]

end PlanarPDE.AllPathSourceRobin
