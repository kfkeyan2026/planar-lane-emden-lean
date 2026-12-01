import ProjectionHalfPlaneReflectionLp

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem reflection_lower_product_integrable {f ψ : E → ℝ}
    (hi : Integrable (fun x => f x * ψ (normalReflection x)) (volume.restrict UpperHalfPlane)) :
    Integrable (fun x => f (normalReflection x)*ψ x) (volume.restrict LowerHalfPlane) := by
  have h := normalReflection_lower_to_upper.integrable_comp_of_integrable hi
  change Integrable (fun x => f (normalReflection x) * ψ (normalReflection (normalReflection x)))
    (volume.restrict LowerHalfPlane) at h
  simpa only [normalReflection_apply,normalReflectionFun_involutive] using h

theorem reflection_lower_product_integral (f ψ : E → ℝ) :
    (∫ x in LowerHalfPlane, f (normalReflection x)*ψ x) =
      ∫ x in UpperHalfPlane, f x*ψ (normalReflection x) := by
  have h := normalReflection_lower_to_upper.integral_comp
    normalReflection.toHomeomorph.measurableEmbedding (fun x => f x*ψ (normalReflection x))
  simpa only [normalReflection_apply,normalReflectionFun_involutive] using h

theorem evenExtension_integral_mul {f ψ : E → ℝ}
    (h₁ : Integrable (fun x => f x*ψ x) (volume.restrict UpperHalfPlane))
    (h₂ : Integrable (fun x => f x*ψ (normalReflection x)) (volume.restrict UpperHalfPlane)) :
    (∫ x, evenExtension f x*ψ x) =
      ∫ x in UpperHalfPlane, f x*(ψ x+ψ (normalReflection x)) := by
  have hu := (integrable_indicator_iff upperHalfPlane_measurable).mpr h₁
  have hl := (integrable_indicator_iff lowerHalfPlane_measurable).mpr
    (reflection_lower_product_integrable h₂)
  have he : (fun x => evenExtension f x*ψ x) =ᵐ[volume]
      (fun x => UpperHalfPlane.indicator (fun x => f x*ψ x) x +
        LowerHalfPlane.indicator (fun x => f (normalReflection x)*ψ x) x) := by
    filter_upwards [evenExtension_eq_ae_indicators f] with x hx
    rw [hx,add_mul]
    congr 1
    · by_cases hs : x ∈ UpperHalfPlane <;> simp [hs]
    · by_cases hs : x ∈ LowerHalfPlane <;> simp [hs]
  rw [integral_congr_ae he,integral_add hu hl,
    integral_indicator upperHalfPlane_measurable,integral_indicator lowerHalfPlane_measurable,
    reflection_lower_product_integral,← integral_add h₁ h₂]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by change f x*ψ x+f x*ψ (normalReflection x)=_; ring

theorem oddExtension_integral_mul {f ψ : E → ℝ}
    (h₁ : Integrable (fun x => f x*ψ x) (volume.restrict UpperHalfPlane))
    (h₂ : Integrable (fun x => f x*ψ (normalReflection x)) (volume.restrict UpperHalfPlane)) :
    (∫ x, oddExtension f x*ψ x) =
      ∫ x in UpperHalfPlane, f x*(ψ x-ψ (normalReflection x)) := by
  have hu := (integrable_indicator_iff upperHalfPlane_measurable).mpr h₁
  have hl := (integrable_indicator_iff lowerHalfPlane_measurable).mpr
    (reflection_lower_product_integrable h₂)
  have he : (fun x => oddExtension f x*ψ x) =
      (fun x => UpperHalfPlane.indicator (fun x => f x*ψ x) x -
        LowerHalfPlane.indicator (fun x => f (normalReflection x)*ψ x) x) := by
    funext x
    rw [oddExtension_eq_indicators]
    change (UpperHalfPlane.indicator f x - LowerHalfPlane.indicator (f ∘ normalReflection) x)*ψ x = _
    rw [sub_mul]
    congr 1
    · by_cases hs : x ∈ UpperHalfPlane <;> simp [hs]
    · by_cases hs : x ∈ LowerHalfPlane <;> simp [hs]
  rw [he,integral_sub hu hl,
    integral_indicator upperHalfPlane_measurable,integral_indicator lowerHalfPlane_measurable,
    reflection_lower_product_integral,← integral_sub h₁ h₂]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by change f x*ψ x-f x*ψ (normalReflection x)=_; ring

end RadialPower.ProjectionBoundaryRegularity
