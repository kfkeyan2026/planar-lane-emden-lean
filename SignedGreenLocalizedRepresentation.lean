import SignedGreenRegularTraceSub
import SignedGreenTruncatedTrace
import SignedGreenHarmonicCorrection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open MatchingGreen ProjectionWeak ProjectionSpatial ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem indicator_weighted_integral {Ω : Set E} (hΩ : MeasurableSet Ω)
    (χ f k : E → ℝ) :
    (∫y,Ω.indicator (fun y=>χ y*f y) y*k y)=∫y in Ω,(χ y*k y)*f y := by
  rw [← integral_indicator hΩ]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases hy : y∈Ω
  · simp only [indicator_of_mem hy]
    ring
  · simp only [indicator_of_notMem hy,zero_mul]

theorem integrable_indicator_weighted_iff {Ω : Set E} (hΩ : MeasurableSet Ω)
    (χ f k : E → ℝ) :
    Integrable (fun y=>Ω.indicator (fun y=>χ y*f y) y*k y) ↔
      IntegrableOn (fun y=>(χ y*k y)*f y) Ω := by
  have he : (fun y=>Ω.indicator (fun y=>χ y*f y) y*k y)=
      Ω.indicator (fun y=>(χ y*k y)*f y) := by
    funext y
    by_cases hy : y∈Ω
    · simp only [indicator_of_mem hy]
      ring
    · simp only [indicator_of_notMem hy,zero_mul]
  rw [he,integrable_indicator_iff hΩ]

/-- The literal localized canonical Green integral is the genuine zero-trace
variational solution for its actual bounded measurable source. -/
theorem localized_canonicalGreen_isH01Poisson {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (χ : E → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ⊆Ω)
    {f : E → ℝ} (hf : AEStronglyMeasurable f (volume.restrict Ω))
    {M : ℝ} (hM : 0≤M) (hbound : ∀ᵐx∂volume.restrict Ω,|f x|≤M) :
    IsH01Poisson Ω (fun y=>χ y*f y)
      (fun x=>∫y in Ω,(χ y*canonicalGreen hΩ hb hgraph (x,y))*f y) := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hfi : IntegrableOn f Ω := memLp_one_iff_integrable.mp
    (MemLp.of_bound hf M (by simpa only [Real.norm_eq_abs] using hbound))
  obtain ⟨B,hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hχ.continuousOn
  let A := |B|+1
  have hA : 0≤A := by dsimp [A]; positivity
  have hbχ (x : E) (hx : x∈Ω) : |χ x|≤A := by
    have hh := hB x (subset_closure hx)
    rw [Real.norm_eq_abs] at hh
    exact hh.trans ((le_abs_self B).trans (by dsimp [A]; linarith))
  have hmeas : AEStronglyMeasurable (fun x=>χ x*f x) (volume.restrict Ω) :=
    hχ.aestronglyMeasurable.restrict.mul hf
  have hsrcbound : ∀ᵐx∂volume.restrict Ω,|χ x*f x|≤A*M := by
    filter_upwards [hbound,ae_restrict_mem hΩ.measurableSet] with x hfx hx
    rw [abs_mul]
    exact mul_le_mul (hbχ x hx) hfx (abs_nonneg _) hA
  have hsri : IntegrableOn (fun x=>χ x*f x) Ω := memLp_one_iff_integrable.mp
    (MemLp.of_bound hmeas (A*M) (by simpa only [Real.norm_eq_abs] using hsrcbound))
  let g := Ω.indicator (fun x=>χ x*f x)
  have hg : Integrable g := (integrable_indicator_iff hΩ.measurableSet).mpr hsri
  have hgs : ∀ᵐy∂volume,y∉tsupport χ → g y=0 := Eventually.of_forall fun y hy=>by
    by_cases hym : y∈Ω
    · simp [g,indicator_of_mem hym,image_eq_zero_of_notMem_tsupport hy]
    · simp [g,indicator_of_notMem hym]
  have hgb : ∀ᵐy∂volume,|g y|≤A*M := by
    have hh := (ae_restrict_iff' hΩ.measurableSet).mp hsrcbound
    filter_upwards [hh] with y hy
    by_cases hym : y∈Ω
    · simpa only [g,indicator_of_mem hym] using hy hym
    · simpa only [g,indicator_of_notMem hym,abs_zero] using mul_nonneg hA hM
  obtain ⟨d,hd,hthick⟩ := hc.isCompact.exists_cthickening_subset_open hΩ hs
  have hball (y : E) (hy : y∈tsupport χ) : ball y d⊆Ω :=
    ball_subset_closedBall.trans ((closedBall_subset_cthickening hy d).trans hthick)
  let L := fun x=>∫y in Ω,(χ y*logBoundaryDatum y d hd x)*f y
  let H := fun x=>∫y in Ω,(χ y*regularPartJoint hΩ hb hgraph (x,y))*f y
  let Q := fun x=>∫y,g y*planarLogKernel (innerLogCutoff d hd) (x-y)
  have hQ : DeGiorgi.MemH01 Q Ω :=
    (small_truncated_potential_memH01 hΩ hc.isCompact hd hthick hg hgs (mul_nonneg hA hM) hgb).2.2.2
  have hNL (x : E) : newtonPotential g x-L x=Q x := by
    have he := (newton_minus_common_lifting_eq hc.isCompact hd hg hgs hgb x).2.2
    rw [indicator_weighted_integral hΩ.measurableSet χ f (fun y=>logBoundaryDatum y d hd x)] at he
    exact he
  have hHL : DeGiorgi.MemH01 (fun x=>H x-L x) Ω :=
    original_regularPart_integral_trace_sub hΩ hb hgraph χ hχ hs hd hball hfi
  have hH : IsWeakHarmonic Ω H := original_regularPart_integral_weak_harmonic hΩ hb hgraph χ hχ hs hfi
  obtain ⟨R,hR,hΩR⟩ := hb.subset_closedBall_lt 0 (0:E)
  obtain ⟨_,_,hnew⟩ := domain_bounded_newton_C1_holder hΩ hR hΩR
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
  obtain ⟨N,hN,hNe,_hNB,_hNH,hforce⟩ := hnew (fun x=>χ x*f x) hmeas (A*M) (mul_nonneg hA hM) hsrcbound
  have hHN : DeGiorgi.MemH01 (fun x=>H x-N x) Ω := by
    apply memH01_of_ae (hHL.add (hQ.smul (-1)))
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    have hn := hNe (hΩR hx)
    have he := hNL x
    change (H x-L x)+(-1)*Q x=H x-N x
    change N x=newtonPotential g x at hn
    linarith
  have hp := isH01Poisson_of_C1_harmonic_correction hΩ hb hN hforce hH hHN
  apply hp.congr_ae
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  have hNat := (newton_minus_common_lifting_eq hc.isCompact hd hg hgs hgb x).1
  have hReg : ContinuousOn (fun y=>χ y*regularPartJoint hΩ hb hgraph (x,y)) (closure Ω) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((localized_regularPart_continuous hΩ hb hgraph Subset.rfl χ hχ hs).comp
        ((continuous_const : Continuous (fun _ : closure Ω=>(⟨x,subset_closure hx⟩ : closure Ω))).prodMk continuous_id))
  have hRi := (integrable_indicator_weighted_iff hΩ.measurableSet χ f
    (fun y=>regularPartJoint hΩ hb hgraph (x,y))).mpr
      (original_continuous_weight_integrable hΩ hb hReg hfi)
  rw [hNe (hΩR hx)]
  change newtonPotential g x-H x= _
  rw [← indicator_weighted_integral hΩ.measurableSet χ f
    (fun y=>canonicalGreen hΩ hb hgraph (x,y))]
  rw [show (fun y=>g y*canonicalGreen hΩ hb hgraph (x,y))=
      (fun y=>g y*(-(2*Real.pi)⁻¹*Real.log ‖x-y‖)-g y*regularPartJoint hΩ hb hgraph (x,y)) from by
        funext y; simp only [canonicalGreen]; ring]
  rw [integral_sub hNat hRi,indicator_weighted_integral hΩ.measurableSet χ f
    (fun y=>regularPartJoint hΩ hb hgraph (x,y))]
  rfl

/-- Every actual zero-trace weak solution has the literal Green representative
almost everywhere; no integral representation is assumed. -/
theorem weak_solution_ae_localized_canonicalGreen {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (χ : E → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ⊆Ω)
    {f : E → ℝ} (hf : AEStronglyMeasurable f (volume.restrict Ω))
    {M : ℝ} (hM : 0≤M) (hbound : ∀ᵐx∂volume.restrict Ω,|f x|≤M)
    {P : E → ℝ} (hP : IsH01Poisson Ω (fun y=>χ y*f y) P) :
    P =ᵐ[volume.restrict Ω]
      (fun x=>∫y in Ω,(χ y*canonicalGreen hΩ hb hgraph (x,y))*f y) :=
  hP.ae_unique hΩ hb (localized_canonicalGreen_isH01Poisson hΩ hb hgraph χ hχ hc hs hf hM hbound)

end RadialPower.SignedGreen
