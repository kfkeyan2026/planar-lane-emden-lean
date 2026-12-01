import ProjectionTangentialTranslation
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

namespace RadialPower.ProjectionBoundaryRegularity

theorem translation_pairing {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d)}
    (hΩa : ∀ x : EuclideanSpace ℝ (Fin d), x + a ∈ Ω ↔ x ∈ Ω)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ x in Ω, f (x + a) * g x) =
      ∫ x in Ω, f x * g (x - a) := by
  have hm := translation_preserves_restricted_volume hΩa
  have ht := hm.integral_comp (Homeomorph.addRight a).measurableEmbedding
    (fun x => f x * g (x - a))
  simpa only [sub_eq_add_neg, add_neg_cancel_right] using ht

theorem difference_quotient_pairing {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d)}
    (hΩa : ∀ x : EuclideanSpace ℝ (Fin d), x + a ∈ Ω ↔ x ∈ Ω)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω))
    (h : ℝ) :
    IntegrableOn (fun x => ((f (x + a) - f x) / h) * g x) Ω ∧
    IntegrableOn (fun x => f x * ((g (x - a) - g x) / (-h))) Ω ∧
    (∫ x in Ω, ((f (x + a) - f x) / h) * g x) =
      -(∫ x in Ω, f x * ((g (x - a) - g x) / (-h))) := by
  have hΩneg : ∀ x : EuclideanSpace ℝ (Fin d), x + -a ∈ Ω ↔ x ∈ Ω := by
    intro x
    simpa only [neg_add_cancel_right] using (hΩa (x + -a)).symm
  have hfa : MemLp (fun x => f (x + a)) 2 (volume.restrict Ω) :=
    hf.comp_measurePreserving (translation_preserves_restricted_volume hΩa)
  have hga : MemLp (fun x => g (x - a)) 2 (volume.restrict Ω) := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      hg.comp_measurePreserving (translation_preserves_restricted_volume hΩneg)
  have hfg : Integrable (fun x => f x * g x) (volume.restrict Ω) :=
    hf.integrable_mul hg
  have hafg : Integrable (fun x => f (x + a) * g x) (volume.restrict Ω) :=
    hfa.integrable_mul hg
  have hfga : Integrable (fun x => f x * g (x - a)) (volume.restrict Ω) :=
    hf.integrable_mul hga
  have hleft :
      (fun x => ((f (x + a) - f x) / h) * g x) =
        (fun x => (f (x + a) * g x - f x * g x) * h⁻¹) := by
    funext x
    simp only [div_eq_mul_inv]
    ring
  have hright :
      (fun x => f x * ((g (x - a) - g x) / (-h))) =
        (fun x => (f x * g (x - a) - f x * g x) * (-h)⁻¹) := by
    funext x
    simp only [div_eq_mul_inv]
    ring
  rw [hleft, hright]
  refine ⟨(hafg.sub hfg).mul_const h⁻¹,
    (hfga.sub hfg).mul_const (-h)⁻¹, ?_⟩
  rw [integral_mul_const, integral_mul_const,
    integral_sub hafg hfg, integral_sub hfga hfg,
    translation_pairing hΩa f g]
  simp only [inv_neg]
  ring

#print axioms translation_pairing
#print axioms difference_quotient_pairing

end RadialPower.ProjectionBoundaryRegularity
