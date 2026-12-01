import AllPathSourceRobinActualDirac
import SignedGreenOriginalDomainMeasure

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.AllPathSourceRobin
open NormalizedBoundary

/-- Integration against the literal manuscript probability on the closure
is precisely the original normalized Lebesgue source integral. -/
theorem domain_power_probability_integral (D : Domain) {w : Plane→ℝ}
    (hw : ContinuousOn w (closure D.region)) (hp : ∀x∈D.region,0<w x)
    {b : ℝ} (hb : 0<b) (ψ : Plane→ℝ) :
    (∫y : closure D.region,ψ y∂(domainPowerClosureProbability D w hw hp b hb : Measure (closure D.region)))=
      ∫y in D.region,ψ y*((w y)^b/(∫x in D.region,(w x)^b)) := by
  let f : Plane→ℝ := fun x=>(w x)^b
  have hi : IntegrableOn f D.region := domain_positive_power_integrable D hw hb
  have hn : ∀ᵐx∂volume.restrict D.region,0≤f x := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact Real.rpow_nonneg (hp x hx).le _
  have hm : 0<∫x in D.region,f x := domain_positive_power_integral_pos D hw hp hb
  change (∫y : closure D.region,ψ y∂Measure.comap Subtype.val
    ((domainDensityFinite D f hi).normalize : Measure Plane))=_
  rw [integral_subtype_comap isClosed_closure.measurableSet,
    FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ (domainDensityFinite_ne_zero D f hi hn hm),
    Measure.restrict_smul,integral_smul_nnreal_measure]
  change ((domainDensityFinite D f hi).mass⁻¹ : NNReal) •
    (∫x in closure D.region,ψ x∂(volume.restrict D.region).withDensity (fun y=>ENNReal.ofReal (f y)))=_
  rw [restrict_withDensity isClosed_closure.measurableSet,
    Measure.restrict_restrict isClosed_closure.measurableSet,inter_eq_right.mpr subset_closure,
    integral_withDensity_eq_integral_toReal_smul₀ hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top) ψ]
  simp only [NNReal.smul_def,NNReal.coe_inv,domainDensityFinite_mass D f hi hn,smul_eq_mul]
  have he : (∫x in D.region,(ENNReal.ofReal (f x)).toReal*ψ x)=∫x in D.region,f x*ψ x := by
    apply integral_congr_ae
    filter_upwards [hn] with x hx
    rw [ENNReal.toReal_ofReal hx]
  rw [he,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun _=>by dsimp [f]; ring

/-- The actual probability topology implies the literal continuous-test
source convergence used by the boundary Green integral. -/
theorem domain_power_probability_dirac_tests (D : Domain)
    (w : ℕ→Plane→ℝ) (hw : ∀n,ContinuousOn (w n) (closure D.region))
    (hp : ∀n,∀x∈D.region,0<w n x) (b : ℕ→ℝ) (hb : ∀n,0<b n)
    (a : closure D.region)
    (hweak : Tendsto (fun n=>domainPowerClosureProbability D (w n) (hw n) (hp n) (b n) (hb n))
      atTop (𝓝 (diracProba a))) :
    ∀ψ : Plane→ℝ,ContinuousOn ψ (closure D.region) →
      Tendsto (fun n=>∫y in D.region,ψ y*((w n y)^(b n)/(∫x in D.region,(w n x)^(b n))))
        atTop (𝓝 (ψ a)) := by
  let : CompactSpace (closure D.region) := isCompact_iff_compactSpace.mp D.compact
  intro ψ hψ
  let test : C(closure D.region,ℝ) := ⟨fun y=>ψ y,continuousOn_iff_continuous_domRestrict.mp hψ⟩
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak
    (BoundedContinuousFunction.mkOfCompact test)
  have he (n : ℕ) := domain_power_probability_integral D (hw n) (hp n) (hb n) ψ
  simpa only [BoundedContinuousFunction.mkOfCompact_apply,test,ContinuousMap.coe_mk,he,
    diracProba,ProbabilityMeasure.coe_mk,integral_dirac] using ht

end PlanarPDE.AllPathSourceRobin
