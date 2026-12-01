import NonlinearBCFMomentDerivative
import LinearClosedIntegralOperator

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace RadialPower.TransportCorrection
open ProjectedLinear NonlinearFixedPoint
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine differentiation in the complete closed-domain space gives the
ordinary differentiated constraint as a literal integral on the original Ω.
Both terms are kept, without assuming a fixed orthogonality space. -/
theorem bcf_zero_moments_literal_derivative {ι : Type*} [Fintype ι] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (Q : ℝ → ι → closure Ω →ᵇ ℝ)
    (w : ℝ → (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (DQ : ι → closure Ω →ᵇ ℝ) (dw : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (t₀ : ℝ) (hQ : ∀i,HasDerivAt (fun t => Q t i) (DQ i) t₀)
    (hw : HasDerivAt w dw t₀)
    (hzero : ∀ᶠt in 𝓝 t₀,bcfFiniteMoment (closedIntegralCLM hΩ hb) (Q t) (w t)=0) :
    ∀i,(∫x in Ω,
      closedDatumExtension (DQ i) x *
        (closedDatumExtension (w t₀).1 x+closedDatumExtension (w t₀).2 x)+
      closedDatumExtension (Q t₀ i) x *
        (closedDatumExtension dw.1 x+closedDatumExtension dw.2 x))=0 := by
  have hd := differentiated_bcf_zero_moments (closedIntegralCLM hΩ hb) Q w DQ dw t₀ hQ hw hzero
  intro i
  have he : closedIntegralCLM hΩ hb
      (DQ i*((w t₀).1+(w t₀).2)+Q t₀ i*(dw.1+dw.2))=0 := by
    rw [map_add,hd i,add_neg_cancel]
  rw [closedIntegralCLM_apply] at he
  convert he using 1
  apply integral_congr_ae
  filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
  simp only [closedDatumExtension_apply _ x (subset_closure hx),
    BoundedContinuousFunction.add_apply,BoundedContinuousFunction.mul_apply]

end RadialPower.TransportCorrection
