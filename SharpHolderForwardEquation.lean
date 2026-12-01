import SharpHolderAugmentedForward

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set MeasureTheory
open scoped Topology BigOperators NNReal BoundedContinuousFunction
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis.Schauder ProjectedLinear ProjectionWeak
open ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem c2ZeroHolderRepresentative_hessian_holder {Ω : Set E} {α : ℝ≥0}
    (hUD : UniqueDiffOn ℝ (closure Ω)) (J : C2ZeroHolderSpace α Ω hUD) :
    HolderOnWith ‖J.val (2 : Fin 3)‖₊ α
      (iteratedFDerivWithin ℝ 2 (c2ZeroHolderRepresentative hUD J) (closure Ω)) (closure Ω) := by
  intro x hx y hy
  have H := boundedHolderSpace_holderWith (J.val (2 : Fin 3)) ⟨x,hx⟩ ⟨y,hy⟩
  rw [(c2ZeroHolderRepresentative_spec hUD J).2.2 (2 : Fin 3) ⟨x,hx⟩,
    (c2ZeroHolderRepresentative_spec hUD J).2.2 (2 : Fin 3) ⟨y,hy⟩] at H
  exact H

theorem holderAugmentedForward_solution {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (hUD : UniqueDiffOn ℝ (closure Ω)) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {ι : Type*} [Fintype ι]
    (a b : BoundedHolderSpace (X := closure Ω) (F := ℝ) α)
    (q : ι → BoundedHolderSpace (X := closure Ω) (F := ℝ) α)
    (t : AugmentedC2ZeroHolder Ω α hUD ι) :
    let H := holderAugmentedForward hΩ hb hUD hα a b q t
    ContinuousPrescribedCoupledSolution Ω
      (closedDatumExtension (holderToBoundedContinuous hα a))
      (closedDatumExtension (holderToBoundedContinuous hα b))
      (fun i => closedDatumExtension (holderToBoundedContinuous hα (q i)))
      (closedDatumExtension (holderToBoundedContinuous hα H.1.1))
      (closedDatumExtension (holderToBoundedContinuous hα H.1.2))
      (c2ZeroHolderRepresentative hUD t.1.1) (c2ZeroHolderRepresentative hUD t.1.2) t.2 H.2 := by
  dsimp only
  have hu := c2ZeroHolderRepresentative_spec hUD t.1.1
  have hv := c2ZeroHolderRepresentative_spec hUD t.1.2
  refine ⟨hu.1.continuousOn, hv.1.continuousOn, ?_, ?_, ?_⟩
  · apply isH01Poisson_source_congr hΩ
      (closedC2_zero_isH01Poisson hΩ hb hgraph hu.1 hu.2.1 hα hα1
        (c2ZeroHolderRepresentative_hessian_holder hUD t.1.1))
    intro x hx
    simp only [closedDatumExtension_apply _ x (subset_closure hx), holderToBoundedContinuous_apply,
      holderAugmentedForward_first]
    ring
  · apply isH01Poisson_source_congr hΩ
      (closedC2_zero_isH01Poisson hΩ hb hgraph hv.1 hv.2.1 hα hα1
        (c2ZeroHolderRepresentative_hessian_holder hUD t.1.2))
    intro x hx
    simp only [closedDatumExtension_apply _ x (subset_closure hx), holderToBoundedContinuous_apply,
      holderAugmentedForward_second]
    ring
  · intro i
    exact (holderAugmentedForward_moment hΩ hb hUD hα a b q t i).symm

theorem holderAugmentedForward_eq_of_solution {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hUD : UniqueDiffOn ℝ (closure Ω)) {α : ℝ≥0} (hα : 0 < α)
    {ι : Type*} [Fintype ι]
    (a b : BoundedHolderSpace (X := closure Ω) (F := ℝ) α)
    (q : ι → BoundedHolderSpace (X := closure Ω) (F := ℝ) α)
    (t : AugmentedC2ZeroHolder Ω α hUD ι) (H : AugmentedHolderData Ω α ι)
    (hs : ContinuousPrescribedCoupledSolution Ω
      (closedDatumExtension (holderToBoundedContinuous hα a))
      (closedDatumExtension (holderToBoundedContinuous hα b))
      (fun i => closedDatumExtension (holderToBoundedContinuous hα (q i)))
      (closedDatumExtension (holderToBoundedContinuous hα H.1.1))
      (closedDatumExtension (holderToBoundedContinuous hα H.1.2))
      (c2ZeroHolderRepresentative hUD t.1.1) (c2ZeroHolderRepresentative hUD t.1.2) t.2 H.2) :
    holderAugmentedForward hΩ hb hUD hα a b q t = H := by
  have hu := c2ZeroHolderRepresentative_spec hUD t.1.1
  have hv := c2ZeroHolderRepresentative_spec hUD t.1.2
  apply Prod.ext
  · apply Prod.ext
    · apply boundedHolderSpace_ext
      intro x
      have hc : ContinuousOn
          (fun x => closedDatumExtension (holderToBoundedContinuous hα a) x *
            c2ZeroHolderRepresentative hUD t.1.2 x +
            (closedDatumExtension (holderToBoundedContinuous hα H.1.1) x +
              ∑ i, t.2 i * closedDatumExtension (holderToBoundedContinuous hα (q i)) x))
          (closure Ω) :=
        ((closedDatumExtension _).continuous.continuousOn.mul hv.1.continuousOn).add
          ((closedDatumExtension _).continuous.continuousOn.add
            (continuousOn_finsetSum _ (fun i _ =>
              continuousOn_const.mul (closedDatumExtension _).continuous.continuousOn)))
      have he := weak_poisson_closed_laplacian_identity hΩ hUD hu.1 hc hs.hPu x.property
      simp only [closedDatumExtension_apply _ x x.property, holderToBoundedContinuous_apply] at he
      rw [holderAugmentedForward_first, he]
      ring
    · apply boundedHolderSpace_ext
      intro x
      have hc : ContinuousOn
          (fun x => closedDatumExtension (holderToBoundedContinuous hα b) x *
            c2ZeroHolderRepresentative hUD t.1.1 x +
            (closedDatumExtension (holderToBoundedContinuous hα H.1.2) x +
              ∑ i, t.2 i * closedDatumExtension (holderToBoundedContinuous hα (q i)) x))
          (closure Ω) :=
        ((closedDatumExtension _).continuous.continuousOn.mul hu.1.continuousOn).add
          ((closedDatumExtension _).continuous.continuousOn.add
            (continuousOn_finsetSum _ (fun i _ =>
              continuousOn_const.mul (closedDatumExtension _).continuous.continuousOn)))
      have he := weak_poisson_closed_laplacian_identity hΩ hUD hv.1 hc hs.hPv x.property
      simp only [closedDatumExtension_apply _ x x.property, holderToBoundedContinuous_apply] at he
      rw [holderAugmentedForward_second, he]
      ring
  · funext i
    rw [holderAugmentedForward_moment]
    exact hs.horth i

end RadialPower.SharpSchauder
