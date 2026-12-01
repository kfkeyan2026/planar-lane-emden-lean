import SharpLocalizedLowerSource
import ProjectionCompactSobolevExponent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal InnerProductSpace
namespace RadialPower.SharpSchauder
open ProjectedLinear ProjectionWeak ProjectionBoundaryRegularity ProjectionBoundaryGeometry
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

theorem smoothGradField_zero_outside_support {η : E → ℝ} {x : E}
    (hx : x ∉ tsupport η) : DeGiorgi.smoothGradField η x=0 := by
  ext i
  simp only [DeGiorgi.smoothGradField,PiLp.toLp_apply,fderiv_of_notMem_tsupport ℝ hx,
    zero_apply,PiLp.zero_apply]

theorem graphCutoffCoefficient_tsupport_subset (χ : ℝ → ℝ) (η : E → ℝ) (i : Fin 2) :
    tsupport (graphCutoffCoefficient χ η i) ⊆ tsupport η := by
  apply closure_minimal _ (isClosed_tsupport η)
  intro x hx
  by_contra hn
  apply hx
  simp only [graphCutoffCoefficient,smoothGradField_zero_outside_support hn,
    map_zero,PiLp.zero_apply]

theorem graphLowerSource_zero_outside_support (χ : ℝ → ℝ) (η f u : E → ℝ)
    (S : Set E) {x : E} (hx : x ∉ tsupport η) : graphLowerSource χ η f u S x=0 := by
  have he : η x=0 := image_eq_zero_of_notMem_tsupport hx
  have hc (i : Fin 2) : x ∉ tsupport (graphCutoffCoefficient χ η i) :=
    fun hi => hx (graphCutoffCoefficient_tsupport_subset χ η i hi)
  simp only [graphLowerSource,graphLowerJet,he,zero_mul,
    image_eq_zero_of_notMem_tsupport (hc _),fderiv_of_notMem_tsupport ℝ (hc _),
    fderiv_of_notMem_tsupport ℝ hx,zero_apply,Finset.sum_const_zero,mul_zero,
    add_zero,sub_zero]

/-- The actual weak scalar source equals the supported lower-order
representative on the entire upper half-plane, including outside the chart
patch. Weak derivatives vanish there by their genuine compact support. -/
theorem graph_localized_lower_source_ae_global {c : E} (hc : 0 ≤ c 1)
    {r : ℝ} (hr : 0 < r) {Ω : Set E}
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) {η f u : E → ℝ}
    (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ ball c r)
    (hu : ContDiffOn ℝ 1 u (closedBall c r ∩ {x : E | 0 ≤ x 1}))
    (hs : ball c r ∩ HP ⊆ Ω)
    (wu : DeGiorgi.MemW1pWitness 2 u Ω)
    (wv : DeGiorgi.MemW1pWitness 2 (fun x => η x * Ω.indicator u x) HP)
    (wF : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2
      (fun x => cutoffFlux Ω (graphCoefficientField χ) u η x i) univ) :
    (fun x => cutoffForcing Ω (graphCoefficientField χ) wu.weakGrad f η x -
      (∑ i : Fin 2, (wF i).weakGrad x i) - deriv (deriv χ) (x 0) * wv.weakGrad x 1)
      =ᵐ[volume.restrict HP]
        graphLowerSource χ η f u (closedBall c r ∩ {x : E | 0 ≤ x 1}) := by
  have hHP : IsOpen HP := isOpen_lt continuous_const (by fun_prop)
  have ho := (halfBall_geometry hc hr).1
  have hloc := (ae_restrict_iff' ho.measurableSet).mp
    (graph_localized_lower_source_ae (f:=f) hc hr hχ hη hηc hu hs wu wv wF)
  have hv := compactSupport_weakGrad_ae_indicator hHP hηc
    (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]) wv 1
  have hF (i : Fin 2) : (fun x => (wF i).weakGrad x i) =ᵐ[volume.restrict HP]
      (tsupport η).indicator (fun x => (wF i).weakGrad x i) := by
    have hh := compactSupport_weakGrad_ae_indicator isOpen_univ hηc
      (fun x hx => by
        simp only [cutoffFlux,smoothGradField_zero_outside_support hx,map_zero,smul_zero,
          PiLp.zero_apply]) (wF i) i
    rw [Measure.restrict_univ] at hh
    exact ae_restrict_of_ae hh
  filter_upwards [ae_restrict_of_ae hloc,hv,hF 0,hF 1,ae_restrict_mem hHP.measurableSet]
    with x hx hvx hF0 hF1 hxHP
  by_cases hxs : x ∈ tsupport η
  · exact hx ⟨hηs hxs,hxHP⟩
  · rw [indicator_of_notMem hxs] at hvx hF0 hF1
    simp only [cutoffForcing,image_eq_zero_of_notMem_tsupport hxs,zero_mul,
      smoothGradField_zero_outside_support hxs,inner_zero_right,Fin.sum_univ_two,hF0,hF1,hvx,
      add_zero,sub_zero,mul_zero,graphLowerSource_zero_outside_support χ η f u _ hxs]

end RadialPower.SharpSchauder
