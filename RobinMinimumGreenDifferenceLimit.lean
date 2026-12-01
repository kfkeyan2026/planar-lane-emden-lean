import RobinMinimumCutoffTransport
import RobinMinimumCutoffKernelLimit
import RobinMinimumTransportLimit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PlanarPDE.RobinMinimum
open GreenQuotient LeastEnergy RadialPower.MatchingGreen RadialPower.SignedGreen
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

theorem interiorGreenDifference_iterated_eq {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (φ : Plane→Plane) (f g : Plane→ℝ) :
    (∫x in Ω,∫y in Ω,interiorGreenDifference hΩ hb hg φ (x,y)*f y*g x)=
    ∫x in Ω,∫y in Ω,(canonicalGreen hΩ hb hg (φ x,φ y)-canonicalGreen hΩ hb hg (x,y))*f y*g x := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
  simp only [interiorGreenDifference,indicator_of_mem (show (x,y)∈Ω ×ˢ Ω from ⟨hx,hy⟩)]

/-- Continuous zero-boundary sources have genuine uniform compact-cutoff
approximation. Passing both actual operator pairings and the bounded
Green-difference kernel to that limit identifies their exact difference. -/
theorem green_transport_difference_eq (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    [IsFiniteMeasure (volume.restrict D.region)]
    (r s t : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (1 ≤ s)] [Fact (1 ≤ t)]
    [ENNReal.HolderConjugate s t] (hr : r≠∞)
    (hbound : ∃C : ℝ,∀f : Lp ℝ ∞ (volume.restrict D.region),
      ‖boundedGreenToLp D.isOpen (D.compact.isBounded.subset subset_closure) hg s f‖≤
        C*‖linftyInclusion (volume.restrict D.region) r f‖)
    {a b : Plane} (Φ : AreaTransport D.region a b)
    (f g : Plane→ℝ) (hf : MemLp f ∞ (volume.restrict D.region))
    (hg' : MemLp g ∞ (volume.restrict D.region))
    (hfc : ContinuousOn f (closure D.region)) (hgc : ContinuousOn g (closure D.region))
    (hfz : ∀x∈frontier D.region,f x=0) (hgz : ∀x∈frontier D.region,g x=0) :
    let T := greenLpOperator D.isOpen (D.compact.isBounded.subset subset_closure) hg r s
    let F := hf.toLp f
    let G := hg'.toLp g
    let FΦ := Lp.compMeasurePreserving Φ.map.symm Φ.inverse_preserves_domain F
    let GΦ := Lp.compMeasurePreserving Φ.map.symm Φ.inverse_preserves_domain G
    (∫x in D.region,T (linftyInclusion (volume.restrict D.region) r FΦ) x*
      linftyInclusion (volume.restrict D.region) t GΦ x)-
    (∫x in D.region,T (linftyInclusion (volume.restrict D.region) r F) x*
      linftyInclusion (volume.restrict D.region) t G x)=
    ∫x in D.region,∫y in D.region,
      (canonicalGreen D.isOpen (D.compact.isBounded.subset subset_closure) hg (Φ.map x,Φ.map y)-
       canonicalGreen D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,y))*f y*g x := by
  dsimp only
  let hb := D.compact.isBounded.subset subset_closure
  let μ := volume.restrict D.region
  obtain ⟨χ,hχ,hχone,hχuniform⟩ := interior_cutoff_sequence D
  have hχc n := (hχ n).1
  have hχb n := (hχ n).2.2.2
  obtain ⟨F,hFe,_hFn,hFlim⟩ := cutoff_sources_tendsto_top D χ hχc hχb f hf
    (hχuniform f hfc hfz)
  obtain ⟨G,hGe,_hGn,hGlim⟩ := cutoff_sources_tendsto_top D χ hχc hχb g hg'
    (hχuniform g hgc hgz)
  have ht0 := green_pairing_tendsto_of_top_tendsto D.isOpen hb hg r s t F G
    (hf.toLp f) (hg'.toLp g) hFlim hGlim
  have ht1 := green_pairing_tendsto_of_top_tendsto D.isOpen hb hg r s t _ _ _ _
    (transport_top_tendsto Φ F (hf.toLp f) hFlim)
    (transport_top_tendsto Φ G (hg'.toLp g) hGlim)
  have htdiff := ht1.sub ht0
  let K := interiorGreenDifference D.isOpen hb hg Φ.map
  obtain ⟨C,hC,hKb⟩ := Φ.green_difference_bounds D hg
  have hKm : Measurable K :=
    interiorGreenDifference_measurable D.isOpen hb hg Φ.map Φ.map.continuous Φ.mapsTo
  have hfb : ∀ᵐx∂μ,‖f x‖≤(eLpNorm f ∞ μ).toReal := by
    simpa only [Real.norm_eq_abs] using memLp_top_ae_abs_bound hf
  have hgb : ∀ᵐx∂μ,‖g x‖≤(eLpNorm g ∞ μ).toReal := by
    simpa only [Real.norm_eq_abs] using memLp_top_ae_abs_bound hg'
  have hχae : ∀ᵐx∂μ,∀ᶠn in atTop,χ n x=1 := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact hχone x hx
  obtain ⟨_hiχ,_hiK,htK⟩ := cutoff_kernel_integral_tendsto μ K hKm hC.le
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hKb f g
    hf.aestronglyMeasurable hg'.aestronglyMeasurable hfb hgb χ hχc hχb hχae
  have htK' : Tendsto (fun n=>∫x in D.region,∫y in D.region,
      (canonicalGreen D.isOpen hb hg (Φ.map x,Φ.map y)-canonicalGreen D.isOpen hb hg (x,y))*
        (χ n y*f y)*(χ n x*g x)) atTop
      (𝓝 (∫x in D.region,∫y in D.region,
        (canonicalGreen D.isOpen hb hg (Φ.map x,Φ.map y)-canonicalGreen D.isOpen hb hg (x,y))*f y*g x)) := by
    simpa only [K,μ,interiorGreenDifference_iterated_eq] using htK
  have htdiff' := htdiff.congr' (Eventually.of_forall fun n=>
    cutoff_transport_pairing_difference D.isOpen hb hg r s t hr hbound Φ (χ n)
      (hχ n).1 (hχ n).2.1 (hχ n).2.2.1 hf hg' (F n) (G n) (hFe n) (hGe n))
  exact tendsto_nhds_unique htdiff' htK'

end PlanarPDE.RobinMinimum
