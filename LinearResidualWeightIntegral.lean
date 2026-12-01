import ResidualIntegralKernel
import ResidualWeightFacts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace RadialPower.ProjectedLinear
open Residual
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem scaledBubbleWeight_integrable_mass {σ δ : ℝ} (hσ : 0<σ)
    (hδ : 0<δ) (ξ : Plane) :
    Integrable (scaledBubbleWeight σ δ ξ) ∧
      (∫ x : Plane, scaledBubbleWeight σ δ ξ x)=decayMass (2+σ) := by
  have he : scaledBubbleWeight σ δ ξ = fun x : Plane =>
      (1/δ^2)*(1+‖x-ξ‖/δ)^(-(2+σ)) := by
    funext x
    simp only [scaledBubbleWeight, Real.rpow_neg (by positivity : 0≤1+‖x-ξ‖/δ)]
    field_simp
  rw [he]
  exact ⟨integrable_scaled_decay _ _ _ (by linarith) hδ,
    integral_scaled_decay _ _ _ (by linarith) hδ⟩

/-- The literal original weight has an actual domain integral bounded
independently of all centres and positive concentration scales. -/
theorem residualWeight_integrable_uniform {n : ℕ} {Ω : Set Plane}
    (hb : Bornology.IsBounded Ω) {σ : ℝ} (hσ : 0<σ) :
    ∃ C : ℝ, 0<C ∧ ∀ (δ : Fin n→ℝ) (ξ : Fin n→Plane),
      (∀i,0<δ i) → IntegrableOn (residualWeight σ δ ξ) Ω ∧
        (∫ x in Ω, residualWeight σ δ ξ x) ≤ C := by
  have hv : volume Ω ≠ ∞ := hb.measure_lt_top.ne
  have hc : IntegrableOn (fun _ : Plane => (1:ℝ)) Ω := integrableOn_const hv
  refine ⟨(volume Ω).toReal+n*decayMass (2+σ)+1,by
    have hm := decayMass_nonneg (2+σ)
    positivity,?_⟩
  intro δ ξ hδ
  have hi (i : Fin n) := (scaledBubbleWeight_integrable_mass hσ (hδ i) (ξ i)).1
  have hsum : IntegrableOn (fun x : Plane=>∑ i,scaledBubbleWeight σ (δ i) (ξ i) x) Ω :=
    integrable_finsetSum _ (fun i _ => (hi i).integrableOn)
  refine ⟨hc.add hsum,?_⟩
  change (∫ x in Ω, 1+∑i,scaledBubbleWeight σ (δ i) (ξ i) x) ≤ _
  rw [integral_add hc hsum,integral_finsetSum _ (fun i _ => (hi i).integrableOn)]
  have hm (i : Fin n) : (∫ x in Ω,scaledBubbleWeight σ (δ i) (ξ i) x) ≤ decayMass (2+σ) := by
    have hh := setIntegral_le_integral (s:=Ω) (hi i)
      (Filter.Eventually.of_forall (fun x => (scaledBubbleWeight_pos σ (hδ i) (ξ i) x).le))
    exact hh.trans_eq (scaledBubbleWeight_integrable_mass hσ (hδ i) (ξ i)).2
  have hs := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hm i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [integral_const,measureReal_restrict_apply_univ]
  simp only [Measure.real,smul_eq_mul,mul_one]
  linarith

/-- Actual domination by the original weight gives genuine source L1
integrability and a common integral bound, without smoothness of the source. -/
theorem residualWeight_source_integral_uniform {n : ℕ} {Ω : Set Plane}
    (hb : Bornology.IsBounded Ω) {σ : ℝ} (hσ : 0<σ) :
    ∃ C : ℝ, 0<C ∧ ∀ (δ : Fin n→ℝ) (ξ : Fin n→Plane),
      (∀i,0<δ i) → ∀ (f : Plane→ℝ) (H : ℝ), 0≤H →
      AEStronglyMeasurable f (volume.restrict Ω) →
      (∀ᵐx ∂volume.restrict Ω, |f x|≤H*residualWeight σ δ ξ x) →
      IntegrableOn f Ω ∧ (∫x in Ω,|f x|)≤C*H := by
  obtain ⟨C,hC,hw⟩ := residualWeight_integrable_uniform (n:=n) hb hσ
  refine ⟨C,hC,?_⟩
  intro δ ξ hδ f H hH hf hbound
  obtain ⟨hi,hint⟩ := hw δ ξ hδ
  have hiH := hi.const_mul H
  have hif : IntegrableOn f Ω := hiH.mono' hf (by simpa only [Real.norm_eq_abs] using hbound)
  refine ⟨hif,?_⟩
  calc
    _ ≤ ∫x in Ω,H*residualWeight σ δ ξ x :=
      integral_mono_ae hif.abs hiH hbound
    _ = H*(∫x in Ω,residualWeight σ δ ξ x) := integral_const_mul _ _
    _ ≤ C*H := by nlinarith

end RadialPower.ProjectedLinear
#print axioms RadialPower.ProjectedLinear.scaledBubbleWeight_integrable_mass
#print axioms RadialPower.ProjectedLinear.residualWeight_integrable_uniform
#print axioms RadialPower.ProjectedLinear.residualWeight_source_integral_uniform
