import PaperMorseSelectedIndexLower
import PaperMorseSelectedRelativeTransport

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal BigOperators
namespace PlanarArxiv.BranchSeparation
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry
open Construction GroundStateEnergy ProjectedSchur RadialPower.Matching
local notation "E" => PlanarPDE.Plane

theorem finite_form_negative_index {V:Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (q:V→ℝ):IsGreatest (PaperRelativeIndex.negativeDimensions q) (sSup (PaperRelativeIndex.negativeDimensions q)):=by
  have hsub:PaperRelativeIndex.negativeDimensions q⊆Iic (Module.finrank ℝ V):=by
    rintro d ⟨S,_,rfl⟩
    exact Submodule.finrank_le S
  have hn:(PaperRelativeIndex.negativeDimensions q).Nonempty:=by
    refine ⟨0,⊥,?_,by simp⟩
    intro x hx hne
    exact (hne (by simpa using hx)).elim
  have hb:BddAbove (PaperRelativeIndex.negativeDimensions q):=⟨Module.finrank ℝ V,hsub⟩
  exact ⟨Nat.sSup_mem hn hb,fun _ hx=>le_csSup hb hx⟩

def configurationMorseIndex {N:ℕ} (L:(Fin N→E)→L[ℝ](Fin N→E)):ℕ:=
  sSup (PaperRelativeIndex.negativeDimensions (fun x=>MorseDirections.corePair (coordinateHessian L x) x))

theorem SelectedPhysicalBranch.relative_index_formula {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {N:ℕ} {k₀ k₁:ℝ} {a:Fin N→E} (F:SelectedPhysicalBranch D hg k₀ k₁ a)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα₁:α<1) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hd:∀p hp,(F.B p hp).d=(F.A p hp).d) (hc:∀p hp κ,((F.A p hp).a (κ,F.Ξ p hp κ)).c=0)
    (L:(Fin N→E)≃L[ℝ](Fin N→E))
    (hL:HasFDerivAt (canonicalInteractionGradient D.isOpen (D.compact.isBounded.subset subset_closure) hg)
      L.toContinuousLinearMap a) (one:1∈Icc k₀ k₁):
    ∀ᶠp:ℝ in atTop,∃hp:F.P≤p,∃hp₂:2≤p,∃hq:∀κ:Icc k₀ k₁,2≤(κ:ℝ)*p,
      ∀κ:Icc k₀ k₁,∀basis:HilbertBasis ℕ ℝ (Energy D.isOpen),∀ᶠn in atTop,
      IsGreatest (PaperRelativeIndex.negativeDimensions
        (fun z:PublicHilbertExhaustion.U basis n×PublicHilbertExhaustion.U basis n=>
          physicalHessian (weightV D (F.W p hp κ) hp₂) (weightU D (F.W p hp κ) (hq κ)) (z.1,z.2)))
        (n+(N+configurationMorseIndex L.toContinuousLinearMap)):=by
  let κ₀:Icc k₀ k₁:=⟨1,one⟩
  have hl:=finite_form_negative_index (fun x=>MorseDirections.corePair (coordinateHessian L.toContinuousLinearMap x) x)
  have hu:=F.scalar_index_upper hholder hα hα₁ hk₀ hk hd hc L hL κ₀ rfl hl
  have hlower:=F.scalar_index_lower hholder hα hα₁ hk₀ hk hc L.toContinuousLinearMap hL κ₀ rfl hl.1
  filter_upwards [hu,hlower,eventually_ge_atTop F.P,eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (2/k₀)] with p hu hlower hp hp₂ hq₀
  have hq (κ:Icc k₀ k₁):2≤(κ:ℝ)*p:=((div_le_iff₀ hk₀).mp hq₀).trans
    (by rw [mul_comm];exact mul_le_mul_of_nonneg_right κ.property.1 (by linarith))
  obtain ⟨d,hd₁,hd₂⟩:=hu hp hp₂
  have he:d=N+configurationMorseIndex L.toContinuousLinearMap:=le_antisymm hd₁ (hd₂.2 (hlower hp hp₂))
  rw [he] at hd₂
  exact ⟨hp,hp₂,hq,F.relative_index_from_scalar p hp hp₂ hq κ₀ rfl _ hd₂⟩

/-- Original ratio intervals can be arbitrary compact positive intervals.
The scalar endpoint is included in the construction before restriction. -/
theorem constructed_relative_morse_index (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα₁:α<1) (hconn:IsPreconnected D.region) {k₀ k₁:ℝ} (hk₀:0<k₀) (hk:k₀≤k₁)
    {N:ℕ} [NeZero N] {a:Fin N→E} (ha:a∈admissibleConfigurations N D.region)
    (L:(Fin N→E)≃L[ℝ](Fin N→E))
    (hL:HasFDerivAt (canonicalInteractionGradient D.isOpen (D.compact.isBounded.subset subset_closure) hg)
      L.toContinuousLinearMap a)
    (hc:canonicalInteractionGradient D.isOpen (D.compact.isBounded.subset subset_closure) hg a=0):
    ∃F:SelectedPhysicalBranch D hg (min k₀ 1) (max k₁ 1) a,
    ∀ᶠp:ℝ in atTop,∃hp:F.P≤p,∃hp₂:2≤p,∀κ:Icc k₀ k₁,
      let t:Icc (min k₀ 1) (max k₁ 1):=⟨(κ:ℝ),(min_le_left _ _).trans κ.property.1,κ.property.2.trans (le_max_left _ _)⟩
      ∃hq:2≤(κ:ℝ)*p,∀basis:HilbertBasis ℕ ℝ (Energy D.isOpen),∀ᶠn in atTop,
      IsGreatest (PaperRelativeIndex.negativeDimensions
        (fun z:PublicHilbertExhaustion.U basis n×PublicHilbertExhaustion.U basis n=>
          physicalHessian (weightV D (F.W p hp t) hp₂) (weightU D (F.W p hp t) hq) (z.1,z.2)))
        (n+(N+configurationMorseIndex L.toContinuousLinearMap)):=by
  have h₀:0 < min k₀ 1:=lt_min hk₀ zero_lt_one
  have hle:min k₀ 1 ≤ max k₁ 1:=(min_le_left _ _).trans (hk.trans (le_max_left _ _))
  obtain ⟨F,hd,hz⟩:=selected_physical_branch_exists_with_data D hg hholder hα hα₁ hconn h₀ hle ha L hL hc
  refine ⟨F,?_⟩
  filter_upwards [F.relative_index_formula hholder hα hα₁ h₀ hle hd hz L hL ⟨min_le_right _ _,le_max_right _ _⟩] with p hp
  obtain ⟨hp,hp₂,hq,hh⟩:=hp
  refine ⟨hp,hp₂,?_⟩
  intro κ t
  exact ⟨hq t,hh t⟩

end PlanarArxiv.BranchSeparation
