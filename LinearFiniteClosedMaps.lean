import LinearOrthogonalityMaps
import LinearClosedIntegralOperator
import Mathlib.Analysis.Normed.Operator.Mul

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory
open scoped BoundedContinuousFunction BigOperators
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Restrict a genuinely continuous datum to the compact closed domain. -/
def closedContinuousDatum {Ω : Set E} (hb : Bornology.IsBounded Ω)
    (f : E → ℝ) (hf : ContinuousOn f (closure Ω)) : closure Ω →ᵇ ℝ := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  exact BoundedContinuousFunction.mkOfCompact
    ⟨fun x => f x, continuousOn_iff_continuous_domRestrict.mp hf⟩

theorem closedContinuousDatum_apply {Ω : Set E} (hb : Bornology.IsBounded Ω)
    (f : E → ℝ) (hf : ContinuousOn f (closure Ω)) (x : closure Ω) :
    closedContinuousDatum hb f hf x=f x := rfl

theorem closedContinuousDatum_extension {Ω : Set E} (hb : Bornology.IsBounded Ω)
    (f : closure Ω →ᵇ ℝ) :
    closedContinuousDatum hb (closedDatumExtension f) (closedDatumExtension f).continuous.continuousOn=f := by
  ext x
  exact closedDatumExtension_apply f x x.property

theorem closedContinuousDatum_zero {Ω : Set E} (hb : Bornology.IsBounded Ω) :
    closedContinuousDatum hb (fun _ => 0) continuousOn_const=0 := by
  ext x
  rfl

def finiteClosedSource {Ω : Set E} {ι : Type*} [Fintype ι]
    (q : ι → closure Ω →ᵇ ℝ) : (ι → ℝ) →L[ℝ] (closure Ω →ᵇ ℝ) :=
  ∑i, (ContinuousLinearMap.proj i).smulRight (q i)

theorem finiteClosedSource_apply {Ω : Set E} {ι : Type*} [Fintype ι]
    (q : ι → closure Ω →ᵇ ℝ) (c : ι → ℝ) :
    finiteClosedSource q c=∑i,c i • q i := by
  simp [finiteClosedSource]

def finiteClosedOrthogonality {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {ι : Type*} [Fintype ι] (q : ι → closure Ω →ᵇ ℝ) :
    ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi (fun i => (closedWeightedIntegralCLM hΩ hb (q i)).comp
    (ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _))

theorem finiteClosedOrthogonality_apply {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {ι : Type*} [Fintype ι] (q : ι → closure Ω →ᵇ ℝ)
    (u v : closure Ω →ᵇ ℝ) (i : ι) :
    finiteClosedOrthogonality hΩ hb q (u,v) i=
      ∫x in Ω,closedDatumExtension (q i) x*(closedDatumExtension u x+closedDatumExtension v x) := by
  change closedWeightedIntegralCLM hΩ hb (q i) (u+v)=_
  rw [closedWeightedIntegralCLM_apply]
  apply integral_congr_ae
  filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
  simp only [closedDatumExtension_apply _ x (subset_closure hx)]
  rfl

end RadialPower.ProjectedLinear
