import PaperMulticoreEntryData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

theorem eventually_of_nat_shift {P : ℕ→Prop} (N : ℕ)
    (h : ∀ᶠn in atTop,P (n+N)) : ∀ᶠn in atTop,P n := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨M+N,?_⟩
  intro n hn
  have hh := hM (n-N) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at hh

/-- Deleting any finite prefix preserves every asserted conclusion,
including the extended-real double-limit tightness and uniform tails. -/
theorem MulticoreEntry.of_shift {D : Domain}
    {hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q : ℕ→ℝ} {Z : ∀n,Solution D (p n) (q n)}
    {F : Finset (closure D.region)} {ξ : closure D.region→ℕ→Plane} {ρ k₀ k₁ : ℝ}
    (N : ℕ)
    (H : MulticoreEntry D hg (fun n=>p (n+N)) (fun n=>q (n+N)) (fun n=>Z (n+N))
      F (fun a n=>ξ a (n+N)) ρ k₀ k₁) :
    MulticoreEntry D hg p q Z F ξ ρ k₀ k₁ := by
  refine {
    centers := fun a ha=>(tendsto_add_atTop_iff_nat N).mp (H.centers a ha)
    scales := fun a ha=>(tendsto_add_atTop_iff_nat N).mp (H.scales a ha)
    normalization := fun a ha=>eventually_of_nat_shift N (H.normalization a ha)
    scalar := fun a ha=>(tendsto_add_atTop_iff_nat N).mp (H.scalar a ha)
    profile := fun a ha R ε hε=>eventually_of_nat_shift N (H.profile a ha R ε hε)
    tightness := ?_
    tails := ?_
    outer_smooth := H.outer_smooth
    outer := fun S hS hSD hdis ε hε=>eventually_of_nat_shift N (H.outer S hS hSD hdis ε hε) }
  · intro a ha
    have ht := H.tightness a ha
    change Tendsto (fun K=>Filter.limsup
      (fun n=>ENNReal.ofReal (peakSourceTail Z (ξ a) (2*ρ) (n+N) K)) atTop) atTop (𝓝 0) at ht
    have he : (fun K=>Filter.limsup
        (fun n=>ENNReal.ofReal (peakSourceTail Z (ξ a) (2*ρ) (n+N) K)) atTop) =
        (fun K=>Filter.limsup
        (fun n=>ENNReal.ofReal (peakSourceTail Z (ξ a) (2*ρ) n K)) atTop) := by
      funext K
      exact limsup_nat_add (fun n=>ENNReal.ofReal (peakSourceTail Z (ξ a) (2*ρ) n K)) N
    rwa [he] at ht
  · intro m hm hmasses
    obtain ⟨C,hC,ht⟩ := H.tails m hm hmasses
    exact ⟨C,hC,eventually_of_nat_shift N ht⟩

end PlanarArxiv.Multicore
