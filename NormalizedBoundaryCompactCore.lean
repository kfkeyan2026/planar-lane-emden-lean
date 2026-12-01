import NormalizedBoundarySmallMeasureComparison

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology

namespace PlanarPDE.NormalizedBoundary

theorem cooperative_comparison_off_closed_core
    {A F : Set Plane} (hF : IsClosed F) {K : ℝ}
    (hcmp : CooperativeMaximumProperty (A \ F) K)
    {u v a b : Plane → ℝ}
    (hu : ContinuousOn u (closure A)) (hv : ContinuousOn v (closure A))
    (hu2 : ∀ x ∈ A, ContDiffAt ℝ 2 u x) (hv2 : ∀ x ∈ A, ContDiffAt ℝ 2 v x)
    (ha : ∀ x ∈ A, 0 ≤ a x ∧ a x ≤ K) (hb : ∀ x ∈ A, 0 ≤ b x ∧ b x ≤ K)
    (hEqU : ∀ x ∈ A, a x * v x ≤ -Laplacian.laplacian u x)
    (hEqV : ∀ x ∈ A, b x * u x ≤ -Laplacian.laplacian v x)
    (hfront : ∀ x ∈ frontier A, 0 ≤ u x ∧ 0 ≤ v x)
    (hcore : ∀ x ∈ F, 0 ≤ u x ∧ 0 ≤ v x) :
    ∀ x ∈ closure A, 0 ≤ u x ∧ 0 ≤ v x := by
  have hsub : closure (A \ F) ⊆ closure A := closure_mono sdiff_subset
  have hboundary (x : Plane) (hx : x ∈ frontier (A \ F)) : 0 ≤ u x ∧ 0 ≤ v x := by
    have hi : x ∈ frontier (A ∩ Fᶜ) := hx
    rcases frontier_inter_subset A Fᶜ hi with hl | hr
    · exact hfront x hl.1
    · have hxF : x ∈ F := by
        have hf : x ∈ frontier F := by simpa only [frontier_compl] using hr.2
        exact hF.closure_eq ▸ hf.1
      exact hcore x hxF
  have hout := hcmp u v a b (hu.mono hsub) (hv.mono hsub)
    (fun x hx => hu2 x hx.1) (fun x hx => hv2 x hx.1)
    (fun x hx => ha x hx.1) (fun x hx => hb x hx.1)
    (fun x hx => hEqU x hx.1) (fun x hx => hEqV x hx.1) hboundary
  intro x hx
  by_cases hxF : x ∈ F
  · exact hcore x hxF
  · apply hout x
    have hh := hF.isOpen_compl.inter_closure ⟨hxF, hx⟩
    simpa only [inter_comm Fᶜ A, ← sdiff_eq] using hh

theorem compact_strict_pair_positivity_persists
    {X : Type*} [TopologicalSpace X] {t₀ : X} {F : Set Plane} (hF : IsCompact F)
    {u v : X → Plane → ℝ}
    (hu : ∀ x ∈ F, ContinuousAt (fun z : X × Plane => u z.1 z.2) (t₀, x))
    (hv : ∀ x ∈ F, ContinuousAt (fun z : X × Plane => v z.1 z.2) (t₀, x))
    (hpos : ∀ x ∈ F, 0 < u t₀ x ∧ 0 < v t₀ x) :
    ∀ᶠ t in 𝓝 t₀, ∀ x ∈ F, 0 < u t x ∧ 0 < v t x := by
  apply hF.eventually_forall_of_forall_eventually
  intro x hx
  exact ((hu x hx).eventually (Ioi_mem_nhds (hpos x hx).1)).and
    ((hv x hx).eventually (Ioi_mem_nhds (hpos x hx).2))

/-- A compact positive core can be removed before applying the actual
small-measure principle. The smallness constant is uniform over both the open
set and the chosen compact core. -/
theorem cooperative_small_complement_comparison {Ω : Set Plane}
    (hbΩ : Bornology.IsBounded Ω) {K : ℝ} (hK : 0 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A F : Set Plane, IsOpen A → A ⊆ Ω → IsCompact F →
      volume.real (A \ F) ≤ δ →
      ∀ u v a b : Plane → ℝ,
      ContinuousOn u (closure A) → ContinuousOn v (closure A) →
      (∀ x ∈ A, ContDiffAt ℝ 2 u x) → (∀ x ∈ A, ContDiffAt ℝ 2 v x) →
      (∀ x ∈ A, 0 ≤ a x ∧ a x ≤ K) → (∀ x ∈ A, 0 ≤ b x ∧ b x ≤ K) →
      (∀ x ∈ A, a x * v x ≤ -Laplacian.laplacian u x) →
      (∀ x ∈ A, b x * u x ≤ -Laplacian.laplacian v x) →
      (∀ x ∈ frontier A, 0 ≤ u x ∧ 0 ≤ v x) →
      (∀ x ∈ F, 0 ≤ u x ∧ 0 ≤ v x) →
      ∀ x ∈ closure A, 0 ≤ u x ∧ 0 ≤ v x := by
  obtain ⟨δ, hδ, hcmp⟩ := cooperative_small_measure_in_bounded_region hbΩ hK
  refine ⟨δ, hδ, ?_⟩
  intro A F hA hAO hF hvol u v a b hu hv hu2 hv2 ha hb hEqU hEqV hfront hcore
  exact cooperative_comparison_off_closed_core hF.isClosed
    (hcmp (A \ F) (hA.sdiff hF.isClosed) (sdiff_subset.trans hAO) hvol)
    hu hv hu2 hv2 ha hb hEqU hEqV hfront hcore

end PlanarPDE.NormalizedBoundary
