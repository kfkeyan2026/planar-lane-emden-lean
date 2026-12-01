import AnnulusNonuniquenessProbability
import CommonConcentrationOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.AnnulusNonuniqueness
open NormalizedBoundary CommonConcentration
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The actual probability depends only on the same original field on the closure. -/
theorem domain_power_probability_congr (D : Domain) {u v : Plane→ℝ}
    (hu : ContinuousOn u (closure D.region)) (hv : ContinuousOn v (closure D.region))
    (hup : ∀x∈D.region,0<u x) (hvp : ∀x∈D.region,0<v x)
    {b : ℝ} (hb : 0<b) (he : EqOn u v (closure D.region)) :
    domainPowerClosureProbability D u hu hup b hb=domainPowerClosureProbability D v hv hvp b hb := by
  apply ProbabilityMeasure.eq_of_forall_apply_eq
  intro S hS
  apply NNReal.coe_injective
  change (domainPowerClosureProbability D u hu hup b hb : Measure _).real S =
    (domainPowerClosureProbability D v hv hvp b hb : Measure _).real S
  rw [domainPowerClosureProbability_real_apply D hu hup hb hS,
    domainPowerClosureProbability_real_apply D hv hvp hb hS]
  congr 1
  · apply setIntegral_congr_fun
      (((MeasurableEmbedding.subtype_coe isClosed_closure.measurableSet).measurableSet_image' hS).inter D.isOpen.measurableSet)
    intro x hx
    change (u x)^b=(v x)^b
    rw [he (subset_closure hx.2)]
  · apply setIntegral_congr_fun D.isOpen.measurableSet
    intro x hx
    change (u x)^b=(v x)^b
    rw [he (subset_closure hx)]

/-- Half-turn invariance of the actual fields forces invariance of their
true normalized power probability measures. -/
theorem half_turn_probability_invariant (D : Domain)
    (he : ∀x,x∈D.region ↔ planeRotation Real.pi x∈D.region)
    {w : Plane→ℝ} (hw : ContinuousOn w (closure D.region))
    (hpos : ∀x∈D.region,0<w x) {b : ℝ} (hb : 0<b)
    (hhalf : EqOn (fun x=>w (-x)) w (closure D.region)) :
    (domainPowerClosureProbability D w hw hpos b hb).map
      (closureSymmetry (planeRotation Real.pi) he).symm.continuous.measurable.aemeasurable =
    domainPowerClosureProbability D w hw hpos b hb := by
  rw [←domain_power_probability_pullback (planeRotation Real.pi) he hw hpos hb]
  apply domain_power_probability_congr
  simpa only [planeRotation_pi] using hhalf

/-- A half-turn invariant sequence cannot concentrate at an interior point
of a domain that excludes the origin. -/
theorem half_turn_dirac_center_zero (D : Domain)
    (he : ∀x,x∈D.region ↔ planeRotation Real.pi x∈D.region)
    (μ : ℕ→ProbabilityMeasure (closure D.region)) (a : closure D.region)
    (hweak : Tendsto μ atTop (𝓝 (diracProba a)))
    (hinv : ∀n,(μ n).map (closureSymmetry (planeRotation Real.pi) he).symm.continuous.measurable.aemeasurable=μ n) :
    (a:Plane)=0 := by
  let T := (closureSymmetry (planeRotation Real.pi) he).symm
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ (diracProba a) hweak T.continuous
  have hd : (diracProba a).map T.continuous.measurable.aemeasurable=diracProba (T a) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_dirac' T.continuous.measurable a
  have hlim : Tendsto μ atTop (𝓝 (diracProba (T a))) := by
    simpa only [hd,hinv] using hmap
  have hae : a=T a := injective_diracProba (tendsto_nhds_unique hweak hlim)
  have hTa : (T a:Plane)= -(a:Plane) := by
    change (planeRotation Real.pi).symm (a:Plane)= -(a:Plane)
    apply (planeRotation Real.pi).injective
    rw [LinearIsometryEquiv.apply_symm_apply,planeRotation_pi,neg_neg]
  have haa := congrArg (Subtype.val : closure D.region→Plane) hae
  rw [hTa] at haa
  ext i
  have hi := congrArg (fun x : Plane=>x i) haa
  change (a:Plane) i= -((a:Plane) i) at hi
  change (a:Plane) i=0
  linarith

/-- Every sufficiently late member of an arbitrary least-energy exponent path
fails half-turn invariance. The accepted common-concentration theorem is
applied to a genuinely extracted subsequence, with no ordering hypothesis. -/
theorem least_energy_eventually_not_half_turn (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) (hzero : (0:Plane)∉D.region)
    (he : ∀x,x∈D.region ↔ planeRotation Real.pi x∈D.region)
    (p q : ℕ→ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) (hZ : ∀n,LeastEnergy.IsLeastEnergy (Z n)) :
    ∀ᶠn in atTop,¬EqOn (fun x=>((Z n).u (-x),(Z n).v (-x)))
      (fun x=>((Z n).u x,(Z n).v x)) (closure D.region) := by
  by_contra h
  have hfreq : ∃ᶠn in atTop,EqOn (fun x=>((Z n).u (-x),(Z n).v (-x)))
      (fun x=>((Z n).u x,(Z n).v x)) (closure D.region) := by
    simpa only [not_eventually,not_not] using h
  obtain ⟨j,hj,hjfix⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨K,_hK,hKO,_hall,hleast⟩ := original_common_concentration_all_paths D hg hconn
  obtain ⟨k,_hk,_hjk,hp,hq,a,ha,hconc⟩ := hleast p q hpt hqt Z hZ j hj
  have hh := half_turn_dirac_center_zero D he
    (fun n=>domainPowerClosureProbability D (Z (j (k n))).v (Z (j (k n))).continuous_v
      (Z (j (k n))).positive_v (p (j (k n))+1) (by linarith [hp n])) a hconc.1 (by
        intro n
        apply half_turn_probability_invariant D he
        intro x hx
        exact congrArg Prod.snd (hjfix (k n) hx))
  exact hzero (hh ▸ hKO ha)

end PlanarPDE.AnnulusNonuniqueness
