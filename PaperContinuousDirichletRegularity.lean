import PaperOriginalDirichletOperator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary
open RadialPower.ProjectedLinear RadialPower.ProjectionWeak RadialPower.SignedGreen
local notation "E" => PlanarPDE.Plane

/-- Every actual continuous weak representative inherits C1 up to the
original C2 boundary and the actual zero boundary value. -/
theorem continuous_forcing_weak_solution_C1 {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {f u : E → ℝ} (hf : ContinuousOn f (closure Ω))
    (hu : IsH01Poisson Ω f u) (huc : ContinuousOn u (closure Ω)) :
    ContDiffOn ℝ 1 u (closure Ω) ∧ EqOn u (fun _ => 0) (frontier Ω) := by
  let F := closedContinuousDatum hb f hf
  obtain ⟨_,_,_,_,hmain⟩ := exists_compact_dirichlet_operator hΩ hb hg
  obtain ⟨P,hPc,hP,hPz,_,_,_⟩ := hmain F
  have hs : EqOn (closedDatumExtension F) f Ω := by
    intro x hx
    rw [closedDatumExtension_apply F x (subset_closure hx)]
    rfl
  have he := continuous_dirichlet_representatives_unique hΩ hb hu
    (isH01Poisson_source_congr hΩ hP hs) huc hPc.continuousOn
  exact ⟨hPc.congr (fun x hx => he hx),fun x hx => (he (frontier_subset_closure hx)).trans (hPz hx)⟩

/-- No continuity premise is needed on an arbitrary H01 representative to
obtain a genuine closed-C1, zero-trace representative of the same weak solution. -/
theorem continuous_forcing_weak_C1_representative {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {f u : E → ℝ} (hf : ContinuousOn f (closure Ω)) (hu : IsH01Poisson Ω f u) :
    ∃ v : E → ℝ, v =ᵐ[volume.restrict Ω] u ∧ ContDiffOn ℝ 1 v (closure Ω) ∧
      IsH01Poisson Ω f v ∧ EqOn v (fun _ => 0) (frontier Ω) := by
  let F := closedContinuousDatum hb f hf
  obtain ⟨_,_,_,_,hmain⟩ := exists_compact_dirichlet_operator hΩ hb hg
  obtain ⟨P,hPc,hP,hPz,_,_,_⟩ := hmain F
  have hs : EqOn (closedDatumExtension F) f Ω := by
    intro x hx
    rw [closedDatumExtension_apply F x (subset_closure hx)]
    rfl
  have hPf := isH01Poisson_source_congr hΩ hP hs
  exact ⟨P,hPf.ae_unique hΩ hb hu,hPc,hPf,hPz⟩

end PlanarArxiv.Construction
