import LinearResidualWeightIntegral
import LinearTestingSourceBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory
namespace RadialPower.ProjectedLinear
open Residual
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original star norms control genuine source L1 norms, with one
constant before every concentration scale, center and continuous datum. -/
theorem actual_source_pair_star_integral {n : ℕ} {Ω : Set E}
    (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : Fin n → ℝ) (ξ : Fin n → E),
      (∀ i, 0 < δ i) → ∀ f g : E → ℝ,
      ContinuousOn f (closure Ω) → ContinuousOn g (closure Ω) →
      IntegrableOn (fun x => |f x|+|g x|) Ω ∧
      (∫ x in Ω,|f x|+|g x|) ≤
        C*(starGauge Ω (residualWeight σ δ ξ) f+starGauge Ω (residualWeight σ δ ξ) g) := by
  obtain ⟨C,hC,hmain⟩ := residualWeight_source_integral_uniform (n:=n) hb hσ
  refine ⟨C,hC,?_⟩
  intro δ ξ hδ f g hf hg
  have hfw := continuous_datum_starGauge hb hf (fun x _ => (residualWeight_bounds σ δ ξ hδ x).1)
  have hgw := continuous_datum_starGauge hb hg (fun x _ => (residualWeight_bounds σ δ ξ hδ x).1)
  have hfAE : ∀ᵐ x ∂volume.restrict Ω,
      |f x| ≤ starGauge Ω (residualWeight σ δ ξ) f*residualWeight σ δ ξ x := by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    exact hfw.2.2 x hx
  have hgAE : ∀ᵐ x ∂volume.restrict Ω,
      |g x| ≤ starGauge Ω (residualWeight σ δ ξ) g*residualWeight σ δ ξ x := by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    exact hgw.2.2 x hx
  obtain ⟨hfi,hfint⟩ := hmain δ ξ hδ f _ hfw.2.1
    ((hf.mono subset_closure).aestronglyMeasurable hΩ) hfAE
  obtain ⟨hgi,hgint⟩ := hmain δ ξ hδ g _ hgw.2.1
    ((hg.mono subset_closure).aestronglyMeasurable hΩ) hgAE
  refine ⟨hfi.abs.add hgi.abs,?_⟩
  rw [integral_add hfi.abs hgi.abs]
  linarith

end RadialPower.ProjectedLinear
