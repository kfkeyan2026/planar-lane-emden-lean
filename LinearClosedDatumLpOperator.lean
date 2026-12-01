import LinearDirichletData
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal BoundedContinuousFunction
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Restricting continuous closure data to the actual domain is linear in
Lp, even though the chosen global Tietze extensions need not be linear. -/
def closedDatumLpLinearMap {Ω : Set E} (hΩ : IsOpen Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (closure Ω →ᵇ ℝ) →ₗ[ℝ] Lp ℝ p (volume.restrict Ω) where
  toFun f := BoundedContinuousFunction.toLp p (volume.restrict Ω) ℝ (closedDatumExtension f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [BoundedContinuousFunction.coeFn_toLp p (volume.restrict Ω) ℝ (closedDatumExtension (f+g)),
      BoundedContinuousFunction.coeFn_toLp p (volume.restrict Ω) ℝ (closedDatumExtension f),
      BoundedContinuousFunction.coeFn_toLp p (volume.restrict Ω) ℝ (closedDatumExtension g),
      Lp.coeFn_add (BoundedContinuousFunction.toLp p (volume.restrict Ω) ℝ (closedDatumExtension f))
        (BoundedContinuousFunction.toLp p (volume.restrict Ω) ℝ (closedDatumExtension g)),
      self_mem_ae_restrict hΩ.measurableSet] with x hfg hf hg ha hx
    rw [hfg,ha]
    simp only [Pi.add_apply,hf,hg,closedDatumExtension_apply _ x (subset_closure hx)]
    rfl
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [BoundedContinuousFunction.coeFn_toLp p (volume.restrict Ω) ℝ (closedDatumExtension (c • f)),
      BoundedContinuousFunction.coeFn_toLp p (volume.restrict Ω) ℝ (closedDatumExtension f),
      Lp.coeFn_smul c (BoundedContinuousFunction.toLp p (volume.restrict Ω) ℝ (closedDatumExtension f)),
      self_mem_ae_restrict hΩ.measurableSet] with x hcf hf hs hx
    simp only [RingHom.id_apply]
    rw [hcf,hs]
    simp only [Pi.smul_apply,hf,closedDatumExtension_apply _ x (subset_closure hx)]
    rfl

/-- The true bounded restriction operator from closure sup norm to Lp. -/
def closedDatumLpOperator {Ω : Set E} (hΩ : IsOpen Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (closure Ω →ᵇ ℝ) →L[ℝ] Lp ℝ p (volume.restrict Ω) :=
  (closedDatumLpLinearMap hΩ p).mkContinuous
    ‖(BoundedContinuousFunction.toLp p (volume.restrict Ω) ℝ :
      (E →ᵇ ℝ) →L[ℝ] Lp ℝ p (volume.restrict Ω))‖ (by
        intro f
        change ‖BoundedContinuousFunction.toLp p (volume.restrict Ω) ℝ (closedDatumExtension f)‖ ≤ _
        simpa only [closedDatumExtension_norm] using
          (BoundedContinuousFunction.toLp p (volume.restrict Ω) ℝ).le_opNorm (closedDatumExtension f))

theorem closedDatumLpOperator_coeFn {Ω : Set E} (hΩ : IsOpen Ω)
    [IsFiniteMeasure (volume.restrict Ω)] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : closure Ω →ᵇ ℝ) :
    (closedDatumLpOperator hΩ p f : E → ℝ) =ᵐ[volume.restrict Ω] closedDatumExtension f :=
  BoundedContinuousFunction.coeFn_toLp p (volume.restrict Ω) ℝ (closedDatumExtension f)

end RadialPower.ProjectedLinear
