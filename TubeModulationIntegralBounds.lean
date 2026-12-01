import LinearClosedIntegralOperator
import ConstructedNondegenerateMomentBound

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory
open scoped BoundedContinuousFunction
namespace RadialPower.TubeModulation
open ProjectedLinear ConstructedNondegenerate Matching
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- An actual spatial L1 estimate gives the bounded integral pairing with
an arbitrary continuous discrepancy. No spatial derivative of it is used. -/
theorem closed_integral_mul_bound_of_L1 {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω) (q:closure Ω→ᵇℝ)
    {C:ℝ} (hq:(∫x in Ω,|closedDatumExtension q x|)≤C) (b:closure Ω→ᵇℝ) :
    |closedIntegralCLM hΩ hb (q*b)|≤C*‖b‖ := by
  change |closedWeightedIntegralCLM hΩ hb q b|≤_
  rw [closedWeightedIntegralCLM_apply]
  have hh:=norm_integral_le_of_norm_le ((closed_datum_integrable hb q).abs.mul_const ‖b‖)
    (show ∀ᵐx ∂volume.restrict Ω,
      ‖closedDatumExtension q x*closedDatumExtension b x‖≤|closedDatumExtension q x| * ‖b‖ from by
      apply Filter.Eventually.of_forall
      intro x
      rw [norm_mul,Real.norm_eq_abs (closedDatumExtension q x)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [closedDatumExtension_norm] using (closedDatumExtension b).norm_coe_le_norm x)
  rw [Real.norm_eq_abs,integral_mul_const] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))

/-- Literal matching tests have the original scale-independent mass bound. -/
theorem actual_testing_weighted_integral_bound {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω) {χ:ℝ→ℝ} (hχ:Continuous χ)
    (hχb:∀s,|χ s|≤1) {δ:ℝ} (hδ:0<δ) (ξ:E) (h:Fin 2)
    (q:closure Ω→ᵇℝ) (hq:∀x:closure Ω,q x=translationTestingWeight χ δ ξ h x)
    (b:closure Ω→ᵇℝ) : |closedIntegralCLM hΩ hb (q*b)|≤testingMass*‖b‖ := by
  apply closed_integral_mul_bound_of_L1 hΩ hb q
  obtain ⟨hi,hbound⟩:=translationTestingWeight_integrable_bound hχ hχb hδ ξ h
  have he:(∫x in Ω,|closedDatumExtension q x|)=
      ∫x in Ω,|translationTestingWeight χ δ ξ h x|:=by
    apply setIntegral_congr_fun hΩ.measurableSet
    intro x hx
    dsimp only
    rw [closedDatumExtension_apply _ x (subset_closure hx),hq]
  rw [he]
  exact (setIntegral_le_integral hi.abs (ae_of_all _ (fun _=>abs_nonneg _)) (s:=Ω)).trans
    (by simpa only [one_mul,testingMass] using hbound)

end RadialPower.TubeModulation
