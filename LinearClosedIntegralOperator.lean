import LinearDirichletData
import Mathlib.Analysis.Normed.Operator.Mul

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set MeasureTheory
open scoped BoundedContinuousFunction
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The extension is used only to write an ambient integral; its values on
Omega are exactly the original continuous closed-domain data. -/
theorem closed_datum_integrable {Ω:Set E} (hb:Bornology.IsBounded Ω)
    (f:closure Ω →ᵇ ℝ) : IntegrableOn (closedDatumExtension f) Ω :=
  ((closedDatumExtension f).continuous.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

/-- Genuine Lebesgue integration of closed-domain data is a bounded linear
functional, even though the selected Tietze extension itself is not linear. -/
def closedIntegralCLM {Ω:Set E} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω) :
    (closure Ω →ᵇ ℝ) →L[ℝ] ℝ := by
  let L:(closure Ω →ᵇ ℝ) →ₗ[ℝ] ℝ := {
    toFun:=fun f=>∫x in Ω,closedDatumExtension f x
    map_add':=by
      intro f g
      rw [←integral_add (closed_datum_integrable hb f) (closed_datum_integrable hb g)]
      apply integral_congr_ae
      filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
      simp only [closedDatumExtension_apply _ x (subset_closure hx)]
      rfl
    map_smul':=by
      intro c f
      change (∫x in Ω,closedDatumExtension (c • f) x)=c*(∫x in Ω,closedDatumExtension f x)
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
      simp only [closedDatumExtension_apply _ x (subset_closure hx)]
      rfl }
  exact L.mkContinuous (volume.real Ω) (fun f=>by
    change ‖∫x in Ω,closedDatumExtension f x‖≤volume.real Ω*‖f‖
    rw [mul_comm]
    apply norm_setIntegral_le_of_norm_le_const_ae hb.measure_lt_top
    exact ae_of_all _ (fun x=>by
      rw [←closedDatumExtension_norm f]
      exact (closedDatumExtension f).norm_coe_le_norm x))

theorem closedIntegralCLM_apply {Ω:Set E} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (f:closure Ω →ᵇ ℝ) : closedIntegralCLM hΩ hb f=∫x in Ω,closedDatumExtension f x := rfl

/-- The literal weighted integral, with neither an assumed pairing nor an
assumed bound. Its operator dependence on the weight is bounded linear. -/
def closedWeightedIntegralCLM {Ω:Set E} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω) :
    (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ (closure Ω →ᵇ ℝ) (closure Ω →ᵇ ℝ) ℝ
    (closedIntegralCLM hΩ hb)).comp (ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ))

theorem closedWeightedIntegralCLM_apply {Ω:Set E} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (q f:closure Ω →ᵇ ℝ) :
    closedWeightedIntegralCLM hΩ hb q f=∫x in Ω,closedDatumExtension q x*closedDatumExtension f x := by
  change (∫x in Ω,closedDatumExtension (q*f) x)=_
  apply integral_congr_ae
  filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
  simp only [closedDatumExtension_apply _ x (subset_closure hx)]
  rfl

end RadialPower.ProjectedLinear
