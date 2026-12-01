import SignedGreenRegularTraceIntegral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.SignedGreen
open MatchingGreen ProjectionWeak ProjectionSpatial ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem original_continuous_weight_integrable {Ω : Set E}
    (_hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {k f : E → ℝ}
    (hk : ContinuousOn k (closure Ω)) (hf : IntegrableOn f Ω) :
    IntegrableOn (fun y=>k y*f y) Ω := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  let ψ : C(closure Ω,ℝ) := ⟨fun y=>k y,hk.domRestrict⟩
  have hi := ((closedDomain_integrable_iff Ω f).mpr hf).smul_bdd ‖ψ‖
    ψ.continuous.aestronglyMeasurable (Eventually.of_forall fun y=>ψ.norm_coe_le_norm y)
  apply (closedDomain_integrable_iff Ω (fun y=>k y*f y)).mp
  convert hi using 1
  funext y
  simp only [ψ,ContinuousMap.coe_mk,smul_eq_mul,mul_comm,Pi.mul_apply]

/-- This is the literal difference of the two original-domain integrals,
with genuine H01 zero trace. Both scalar integrability facts are proved. -/
theorem original_regularPart_integral_trace_sub {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (χ : E → ℝ) (hχ : Continuous χ) (hs : tsupport χ⊆Ω)
    {d : ℝ} (hd : 0<d) (hball : ∀y∈tsupport χ,Metric.ball y d⊆Ω)
    {f : E → ℝ} (hf : IntegrableOn f Ω) :
    DeGiorgi.MemH01 (fun x=>(∫y in Ω,(χ y*regularPartJoint hΩ hb hgraph (x,y))*f y)-
      ∫y in Ω,(χ y*logBoundaryDatum y d hd x)*f y) Ω := by
  have ht := original_regularPart_integral_trace hΩ hb hgraph χ hχ hs hd hball hf
  apply memH01_of_ae ht
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  have hR : ContinuousOn (fun y=>χ y*regularPartJoint hΩ hb hgraph (x,y)) (closure Ω) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((localized_regularPart_continuous hΩ hb hgraph Subset.rfl χ hχ hs).comp
        ((continuous_const : Continuous (fun _ : closure Ω=>(⟨x,subset_closure hx⟩ : closure Ω))).prodMk continuous_id))
  have hL : ContinuousOn (fun y=>χ y*logBoundaryDatum y d hd x) (closure Ω) :=
    hχ.continuousOn.mul (((logBoundaryDatum_joint_contDiff hd 1).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn)
  have hiR := original_continuous_weight_integrable hΩ hb hR hf
  have hiL := original_continuous_weight_integrable hΩ hb hL hf
  simp_rw [sub_mul]
  exact integral_sub hiR hiL

end RadialPower.SignedGreen
