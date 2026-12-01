import PaperClosedGreenC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary
open RadialPower.ProjectedLinear RadialPower.ProjectionWeak
local notation "E" => PlanarPDE.Plane

/-- Original-C2 compact inverse with the same concrete continuous-source
and within-gradient conclusions used by the construction infrastructure. -/
theorem exists_compact_dirichlet_operator {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x) :
    ∃ T : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ), IsCompactOperator T ∧
      ∃ C : ℝ, 0<C ∧ ∀ f : closure Ω →ᵇ ℝ, ∃ P : E → ℝ,
        ContDiffOn ℝ 1 P (closure Ω) ∧ IsH01Poisson Ω (closedDatumExtension f) P ∧
        EqOn P (fun _ => 0) (frontier Ω) ∧ (∀ x : closure Ω,P x=T f x) ∧
        (∀ x∈closure Ω, |P x|+‖fderivWithin ℝ P (closure Ω) x‖≤C*‖f‖) ∧
        ∀ g Q, EqOn g (closedDatumExtension f) Ω → IsH01Poisson Ω g Q →
          ContinuousOn Q (closure Ω) → ∀ x : closure Ω,Q x=T f x := by
  classical
  by_cases hne : Ω.Nonempty
  · let D : PlanarPDE.Domain := ⟨Ω,hΩ,hb.isCompact_closure,hne⟩
    let T := GreenOperator.closedGreenOperator D hg
    obtain ⟨C,hC,hB⟩ := GreenOperator.closedGreenOperator_uniform_C1 D hg
    refine ⟨T,GreenOperator.closedGreenOperator_compact D hg,C,hC,?_⟩
    intro f
    let P := GreenOperator.potential D hg (closedDatumExtension f)
    refine ⟨P,GreenOperator.closedGreenOperator_closed_C1 D hg f,
      GreenOperator.closedGreenOperator_poisson D hg f,
      (GreenOperator.closedGreenOperator_continuous_zero D hg f).2,
      (fun x => (GreenOperator.closedGreenOperator_apply D hg f x).symm),hB f,?_⟩
    intro g Q he hQ hQc
    exact (GreenOperator.closedGreenOperator_graph D hg f g Q (by
      intro x hx
      exact (he hx).trans (closedDatumExtension_apply f x (subset_closure hx))) hQc).mpr hQ
  · have he : Ω=∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨0,isCompactOperator_zero,1,zero_lt_one,?_⟩
    intro f
    have hP : IsH01Poisson Ω (closedDatumExtension f) (fun _ => 0) := by
      obtain ⟨v,hv,_⟩ := RadialPower.SignedGreen.l2_poisson_exists_unique hΩ hb
        (show MemLp (closedDatumExtension f) 2 (volume.restrict Ω) by simp [he])
      exact hv.congr_ae (by simp [Filter.EventuallyEq,he])
    refine ⟨fun _ => 0,contDiffOn_const,hP,?_,?_,?_,?_⟩
    · intro x hx
      rfl
    · intro x
      rfl
    · intro x hx
      simp
    · intro g Q _ _ _ x
      simpa [he] using x.property

end PlanarArxiv.Construction
