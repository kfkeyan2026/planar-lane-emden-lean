import LinearDirichletData
import Mathlib.Analysis.Normed.Operator.Prod

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set MeasureTheory
open scoped BoundedContinuousFunction
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem integrable_weighted_closedDatum {Ω : Set E} {Q : E → ℝ}
    (hQ : IntegrableOn Q Ω) (f : closure Ω →ᵇ ℝ) :
    IntegrableOn (fun x => Q x*closedDatumExtension f x) Ω :=
  hQ.mul_bdd (closedDatumExtension f).continuous.aestronglyMeasurable
    (ae_of_all _ (fun x => (closedDatumExtension f).norm_coe_le_norm x))

/-- The functional is the literal domain integral against a genuine L1 weight.
Its boundedness and linearity are proved from integrability and agreement of
the selected extensions on the domain; linear extension is not assumed. -/
def domainWeightFunctional {Ω : Set E} (hΩ : IsOpen Ω) (Q : E → ℝ)
    (hQ : IntegrableOn Q Ω) : (closure Ω →ᵇ ℝ) →L[ℝ] ℝ := by
  let L : (closure Ω →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫x in Ω,Q x*closedDatumExtension f x
      map_add' := by
        intro f g
        rw [← integral_add (integrable_weighted_closedDatum hQ f)
          (integrable_weighted_closedDatum hQ g)]
        apply integral_congr_ae
        apply (ae_restrict_iff' hΩ.measurableSet).mpr
        apply ae_of_all
        intro x hx
        simp only [closedDatumExtension_apply _ x (subset_closure hx)]
        change Q x*(f ⟨x,subset_closure hx⟩+g ⟨x,subset_closure hx⟩)=_
        ring
      map_smul' := by
        intro c f
        change (∫x in Ω,Q x*closedDatumExtension (c•f) x)=c*(∫x in Ω,Q x*closedDatumExtension f x)
        rw [←integral_const_mul]
        apply integral_congr_ae
        apply (ae_restrict_iff' hΩ.measurableSet).mpr
        apply ae_of_all
        intro x hx
        simp only [closedDatumExtension_apply _ x (subset_closure hx)]
        change Q x*(c*f ⟨x,subset_closure hx⟩)=c*(Q x*f ⟨x,subset_closure hx⟩)
        ring }
  refine L.mkContinuous (∫x in Ω,|Q x|) ?_
  intro f
  have hbound := norm_integral_le_of_norm_le
    (f := fun x:E => Q x*closedDatumExtension f x)
    (hQ.norm.mul_const ‖f‖) (ae_of_all _ (fun x => by
    rw [norm_mul]
    have hf : ‖closedDatumExtension f x‖≤‖f‖ := by
      rw [←closedDatumExtension_norm f]
      exact (closedDatumExtension f).norm_coe_le_norm x
    exact mul_le_mul_of_nonneg_left hf (norm_nonneg (Q x))))
  simpa only [L,LinearMap.coe_mk,AddHom.coe_mk,integral_mul_const,Real.norm_eq_abs] using hbound

theorem domainWeightFunctional_apply {Ω : Set E} (hΩ : IsOpen Ω) (Q : E → ℝ)
    (hQ : IntegrableOn Q Ω) (f : closure Ω →ᵇ ℝ) :
    domainWeightFunctional hΩ Q hQ f=∫x in Ω,Q x*closedDatumExtension f x := rfl

/-- One coefficient vector contributes the same finite sum to both PDE sources. -/
def commonMultiplierMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (Q : Fin n→X) : (Fin n→ℝ) →L[ℝ] X :=
  ∑i, (ContinuousLinearMap.proj i).smulRight (Q i)

theorem commonMultiplierMap_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (Q : Fin n→X) (c : Fin n→ℝ) : commonMultiplierMap Q c=∑i,c i • Q i := by
  simp [commonMultiplierMap]

def pairedOrthogonalityMap {Ω : Set E} (hΩ : IsOpen Ω) {n : ℕ}
    (Q : Fin n→E→ℝ) (hQ : ∀i,IntegrableOn (Q i) Ω) :
    ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ] (Fin n→ℝ) :=
  ContinuousLinearMap.pi (fun i => (domainWeightFunctional hΩ (Q i) (hQ i)).comp
    (ContinuousLinearMap.fst ℝ _ _+ContinuousLinearMap.snd ℝ _ _))

theorem pairedOrthogonalityMap_apply {Ω : Set E} (hΩ : IsOpen Ω) {n : ℕ}
    (Q : Fin n→E→ℝ) (hQ : ∀i,IntegrableOn (Q i) Ω)
    (u v : closure Ω →ᵇ ℝ) (i : Fin n) :
    pairedOrthogonalityMap hΩ Q hQ (u,v) i=
      ∫x in Ω,Q i x*(closedDatumExtension u x+closedDatumExtension v x) := by
  change (∫x in Ω,Q i x*closedDatumExtension (u+v) x)=_
  apply integral_congr_ae
  apply (ae_restrict_iff' hΩ.measurableSet).mpr
  apply ae_of_all
  intro x hx
  simp only [closedDatumExtension_apply _ x (subset_closure hx)]
  rfl

end RadialPower.ProjectedLinear
