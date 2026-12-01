import SharpHolderForwardEquation
import SharpHolderLiftedInverse
import SharpPrescribedClosedCongruence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set
open scoped Topology BigOperators NNReal BoundedContinuousFunction
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis.Schauder ProjectedLinear ProjectionWeak
open ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

abbrev ClosedHolderCoupledSolution {Ω : Set E} {α : ℝ≥0} (hα : 0 < α)
    {ι : Type*} [Fintype ι]
    (a b : BoundedHolderSpace (X := closure Ω) (F := ℝ) α)
    (q : ι → BoundedHolderSpace (X := closure Ω) (F := ℝ) α)
    (H : AugmentedHolderData Ω α ι) (u v : E → ℝ) (c : ι → ℝ) : Prop :=
  ContinuousPrescribedCoupledSolution Ω
    (closedDatumExtension (holderToBoundedContinuous hα a))
    (closedDatumExtension (holderToBoundedContinuous hα b))
    (fun i => closedDatumExtension (holderToBoundedContinuous hα (q i)))
    (closedDatumExtension (holderToBoundedContinuous hα H.1.1))
    (closedDatumExtension (holderToBoundedContinuous hα H.1.2)) u v c H.2

/-- A true solution operator and its derived usual Holder estimate produce
the augmented differential isomorphism on the entire C2 zero-boundary space. -/
theorem holder_augmented_equiv_of_solution_operator {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (hUD : UniqueDiffOn ℝ (closure Ω)) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {ι : Type*} [Fintype ι]
    (a b : BoundedHolderSpace (X := closure Ω) (F := ℝ) α)
    (q : ι → BoundedHolderSpace (X := closure Ω) (F := ℝ) α)
    (T : AugmentedHolderData Ω α ι →L[ℝ]
      (((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (ι → ℝ)))
    (hT : ∀ H, ClosedHolderCoupledSolution hα a b q H
      (closedDatumExtension (T H).1.1) (closedDatumExtension (T H).1.2) (T H).2)
    (hUnique : ∀ H u v c, ClosedHolderCoupledSolution hα a b q H u v c →
      EqOn u (closedDatumExtension (T H).1.1) (closure Ω) ∧
      EqOn v (closedDatumExtension (T H).1.2) (closure Ω) ∧ c = (T H).2)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAu : ∀ H, ActualC2HolderBound (α : ℝ) (closure Ω)
      (closedDatumExtension (T H).1.1) (A*‖H‖))
    (hBv : ∀ H, ActualC2HolderBound (α : ℝ) (closure Ω)
      (closedDatumExtension (T H).1.2) (B*‖H‖))
    (hzu : ∀ H, EqOn (closedDatumExtension (T H).1.1) (fun _ => 0) (frontier Ω))
    (hzv : ∀ H, EqOn (closedDatumExtension (T H).1.2) (fun _ => 0) (frontier Ω)) :
    ∃ e : AugmentedC2ZeroHolder Ω α hUD ι ≃L[ℝ] AugmentedHolderData Ω α ι,
      ∀ t, e t = holderAugmentedForward hΩ hb hUD hα a b q t := by
  obtain ⟨L,hL⟩ := exists_holder_lifted_inverse hUD T hA hB hAu hBv hzu hzv
  let F := holderAugmentedForward hΩ hb hUD hα a b q
  have hrep (H : AugmentedHolderData Ω α ι) :
      EqOn (c2ZeroHolderRepresentative hUD (L H).1.1)
        (closedDatumExtension (T H).1.1) (closure Ω) ∧
      EqOn (c2ZeroHolderRepresentative hUD (L H).1.2)
        (closedDatumExtension (T H).1.2) (closure Ω) := by
    constructor
    · intro x hx
      rw [← c2ZeroHolderValueCLM_eq_representative hUD _ ⟨x,hx⟩,
        closedDatumExtension_apply _ x hx]
      exact ((hL H).1 ⟨x,hx⟩).1
    · intro x hx
      rw [← c2ZeroHolderValueCLM_eq_representative hUD _ ⟨x,hx⟩,
        closedDatumExtension_apply _ x hx]
      exact ((hL H).1 ⟨x,hx⟩).2
  have hright : Function.RightInverse L F := by
    intro H
    apply holderAugmentedForward_eq_of_solution hΩ hb hUD hα a b q (L H) H
    rw [(hL H).2]
    exact (hT H).congr_closed hΩ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (hrep H).1.symm (hrep H).2.symm
  have hleft : Function.LeftInverse L F := by
    intro t
    have hs := holderAugmentedForward_solution hΩ hb hgraph hUD hα hα1 a b q t
    have hu := hUnique (F t) _ _ _ hs
    apply Prod.ext
    · apply Prod.ext
      · apply c2ZeroHolder_value_ext hUD
        intro x
        rw [c2ZeroHolderValueCLM_eq_representative, c2ZeroHolderValueCLM_eq_representative]
        exact ((hrep (F t)).1 x.property).trans (hu.1 x.property).symm
      · apply c2ZeroHolder_value_ext hUD
        intro x
        rw [c2ZeroHolderValueCLM_eq_representative, c2ZeroHolderValueCLM_eq_representative]
        exact ((hrep (F t)).2 x.property).trans (hu.2.1 x.property).symm
    · exact (hL (F t)).2.trans hu.2.2.symm
  exact ⟨ContinuousLinearEquiv.equivOfInverse F L hleft hright, fun _ => rfl⟩

end RadialPower.SharpSchauder
