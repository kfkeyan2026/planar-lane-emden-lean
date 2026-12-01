import SharpC2ZeroHolderSpace
import SharpClosedLaplacianIdentity
import SharpActualFixedHolderBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set MeasureTheory
open scoped Topology BigOperators NNReal BoundedContinuousFunction
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis.Schauder ProjectedLinear ProjectionWeak
open ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

abbrev AugmentedC2ZeroHolder (Ω : Set E) (α : ℝ≥0)
    (hUD : UniqueDiffOn ℝ (closure Ω)) (ι : Type*) :=
  (C2ZeroHolderSpace α Ω hUD × C2ZeroHolderSpace α Ω hUD) × (ι → ℝ)

def finiteHolderSource {Ω : Set E} {α : ℝ≥0} {ι : Type*} [Fintype ι]
    (q : ι → BoundedHolderSpace (X := closure Ω) (F := ℝ) α) :
    (ι → ℝ) →L[ℝ] BoundedHolderSpace (X := closure Ω) (F := ℝ) α :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (q i)

theorem finiteHolderSource_apply {Ω : Set E} {α : ℝ≥0} {ι : Type*} [Fintype ι]
    (q : ι → BoundedHolderSpace (X := closure Ω) (F := ℝ) α)
    (c : ι → ℝ) (x : closure Ω) :
    finiteHolderSource q c x = ∑ i, c i * q i x := by
  simp [finiteHolderSource, _root_.sum_apply]
  rfl

def c2ZeroHolderNegativeLaplacian {Ω : Set E} {α : ℝ≥0}
    (hUD : UniqueDiffOn ℝ (closure Ω)) :
    C2ZeroHolderSpace α Ω hUD →L[ℝ] BoundedHolderSpace (X := closure Ω) (F := ℝ) α :=
  (holderPostcomposition (-planeHessianTrace)).comp (c2ZeroHolderJetCLM hUD 2)

theorem c2ZeroHolderNegativeLaplacian_apply {Ω : Set E} {α : ℝ≥0}
    (hUD : UniqueDiffOn ℝ (closure Ω)) (J : C2ZeroHolderSpace α Ω hUD)
    (x : closure Ω) :
    c2ZeroHolderNegativeLaplacian hUD J x =
      closedNegativeLaplacian Ω (c2ZeroHolderRepresentative hUD J) x := by
  change -planeHessianTrace (J.val (2 : Fin 3) x) = _
  rw [(c2ZeroHolderRepresentative_spec hUD J).2.2 (2 : Fin 3) x]
  rfl

/-- The actual differential operator on the full zero-boundary Holder
space. Its three outputs are the two PDE residuals and all moments. -/
def holderAugmentedForward {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hUD : UniqueDiffOn ℝ (closure Ω)) {α : ℝ≥0} (hα : 0 < α)
    {ι : Type*} [Fintype ι]
    (a b : BoundedHolderSpace (X := closure Ω) (F := ℝ) α)
    (q : ι → BoundedHolderSpace (X := closure Ω) (F := ℝ) α) :
    AugmentedC2ZeroHolder Ω α hUD ι →L[ℝ] AugmentedHolderData Ω α ι := by
  let U : AugmentedC2ZeroHolder Ω α hUD ι →L[ℝ] C2ZeroHolderSpace α Ω hUD :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let V : AugmentedC2ZeroHolder Ω α hUD ι →L[ℝ] C2ZeroHolderSpace α Ω hUD :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let C : AugmentedC2ZeroHolder Ω α hUD ι →L[ℝ] (ι → ℝ) := ContinuousLinearMap.snd ℝ _ _
  let uv := ((c2ZeroHolderValueCLM hUD).comp U).prod ((c2ZeroHolderValueCLM hUD).comp V)
  let F := (c2ZeroHolderNegativeLaplacian hUD).comp U -
    (boundedHolderMultiplication a).comp ((c2ZeroHolderValueCLM hUD).comp V) -
    (finiteHolderSource q).comp C
  let G := (c2ZeroHolderNegativeLaplacian hUD).comp V -
    (boundedHolderMultiplication b).comp ((c2ZeroHolderValueCLM hUD).comp U) -
    (finiteHolderSource q).comp C
  let R := (finiteClosedOrthogonality hΩ hb (fun i => holderToBoundedContinuous hα (q i))).comp
    (((holderToBoundedContinuous hα).prodMap (holderToBoundedContinuous hα)).comp uv)
  exact (F.prod G).prod R

theorem holderAugmentedForward_first {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hUD : UniqueDiffOn ℝ (closure Ω)) {α : ℝ≥0} (hα : 0 < α)
    {ι : Type*} [Fintype ι]
    (a b : BoundedHolderSpace (X := closure Ω) (F := ℝ) α)
    (q : ι → BoundedHolderSpace (X := closure Ω) (F := ℝ) α)
    (t : AugmentedC2ZeroHolder Ω α hUD ι) (x : closure Ω) :
    (holderAugmentedForward hΩ hb hUD hα a b q t).1.1 x =
      closedNegativeLaplacian Ω (c2ZeroHolderRepresentative hUD t.1.1) x -
      a x * c2ZeroHolderRepresentative hUD t.1.2 x - ∑ i, t.2 i * q i x := by
  change c2ZeroHolderNegativeLaplacian hUD t.1.1 x -
    a x * c2ZeroHolderValueCLM hUD t.1.2 x - finiteHolderSource q t.2 x = _
  rw [c2ZeroHolderNegativeLaplacian_apply, c2ZeroHolderValueCLM_eq_representative,
    finiteHolderSource_apply]

theorem holderAugmentedForward_second {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hUD : UniqueDiffOn ℝ (closure Ω)) {α : ℝ≥0} (hα : 0 < α)
    {ι : Type*} [Fintype ι]
    (a b : BoundedHolderSpace (X := closure Ω) (F := ℝ) α)
    (q : ι → BoundedHolderSpace (X := closure Ω) (F := ℝ) α)
    (t : AugmentedC2ZeroHolder Ω α hUD ι) (x : closure Ω) :
    (holderAugmentedForward hΩ hb hUD hα a b q t).1.2 x =
      closedNegativeLaplacian Ω (c2ZeroHolderRepresentative hUD t.1.2) x -
      b x * c2ZeroHolderRepresentative hUD t.1.1 x - ∑ i, t.2 i * q i x := by
  change c2ZeroHolderNegativeLaplacian hUD t.1.2 x -
    b x * c2ZeroHolderValueCLM hUD t.1.1 x - finiteHolderSource q t.2 x = _
  rw [c2ZeroHolderNegativeLaplacian_apply, c2ZeroHolderValueCLM_eq_representative,
    finiteHolderSource_apply]

theorem holderAugmentedForward_moment {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hUD : UniqueDiffOn ℝ (closure Ω)) {α : ℝ≥0} (hα : 0 < α)
    {ι : Type*} [Fintype ι]
    (a b : BoundedHolderSpace (X := closure Ω) (F := ℝ) α)
    (q : ι → BoundedHolderSpace (X := closure Ω) (F := ℝ) α)
    (t : AugmentedC2ZeroHolder Ω α hUD ι) (i : ι) :
    (holderAugmentedForward hΩ hb hUD hα a b q t).2 i =
      ∫ x in Ω, closedDatumExtension (holderToBoundedContinuous hα (q i)) x *
        (c2ZeroHolderRepresentative hUD t.1.1 x + c2ZeroHolderRepresentative hUD t.1.2 x) := by
  change finiteClosedOrthogonality hΩ hb (fun i => holderToBoundedContinuous hα (q i))
    (holderToBoundedContinuous hα (c2ZeroHolderValueCLM hUD t.1.1),
      holderToBoundedContinuous hα (c2ZeroHolderValueCLM hUD t.1.2)) i = _
  rw [finiteClosedOrthogonality_apply]
  apply integral_congr_ae
  filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
  simp only [closedDatumExtension_apply _ x (subset_closure hx),
    holderToBoundedContinuous_apply, c2ZeroHolderValueCLM_eq_representative]

end RadialPower.SharpSchauder
