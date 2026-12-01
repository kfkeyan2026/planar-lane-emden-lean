import SignedGreenLocalizedRepresentation
import SignedGreenCorrectionRepresentative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open MatchingGreen ProjectionWeak ProjectionSpatial ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The literal localized Green representative is C1 on the entire original
closure, for merely bounded measurable forcing. -/
theorem localized_canonicalGreen_contDiffOn {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (χ : E → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ⊆Ω)
    {f : E → ℝ} (hf : AEStronglyMeasurable f (volume.restrict Ω))
    {M : ℝ} (hM : 0≤M) (hbound : ∀ᵐx∂volume.restrict Ω,|f x|≤M) :
    ContDiffOn ℝ 1 (fun x=>∫y in Ω,(χ y*canonicalGreen hΩ hb hgraph (x,y))*f y) (closure Ω) := by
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
  let H := fun x=>∫y in Ω,(χ y*regularPartJoint hΩ hb hgraph (x,y))*f y
  have hH : ContDiffOn ℝ 1 H (closure Ω) :=
    original_regularPart_integral_contDiffOn hΩ hb hgraph χ hχ hs hfi
  obtain ⟨R,_hR,hΩR⟩ := hb.subset_closedBall_lt 0 (0:E)
  have hclR : closure Ω⊆closedBall 0 R := closure_minimal hΩR isClosed_closedBall
  have hgS : ∀ᵐy∂volume,y∉closedBall (0:E) R → g y=0 :=
    Eventually.of_forall fun y hy=>indicator_of_notMem (fun hyΩ=>hy (hΩR hyΩ)) _
  obtain ⟨_,_,hnew⟩ := bounded_newtonPotential_C1_extension (isBounded_closedBall : Bornology.IsBounded (closedBall (0:E) R))
  obtain ⟨N,hN,hNe,_hNB⟩ := hnew g hg hgS (A*M) (mul_nonneg hA hM) hgb
  have he : EqOn (fun x=>N x-H x)
      (fun x=>∫y in Ω,(χ y*canonicalGreen hΩ hb hgraph (x,y))*f y) (closure Ω) := by
    intro x hx
    have hNat := (newton_minus_common_lifting_eq hc.isCompact (by norm_num : (0:ℝ)<1) hg hgs hgb x).1
    have hReg : ContinuousOn (fun y=>χ y*regularPartJoint hΩ hb hgraph (x,y)) (closure Ω) :=
      continuousOn_iff_continuous_domRestrict.mpr
        ((localized_regularPart_continuous hΩ hb hgraph Subset.rfl χ hχ hs).comp
          ((continuous_const : Continuous (fun _ : closure Ω=>(⟨x,hx⟩ : closure Ω))).prodMk continuous_id))
    have hRi := (integrable_indicator_weighted_iff hΩ.measurableSet χ f
      (fun y=>regularPartJoint hΩ hb hgraph (x,y))).mpr
        (original_continuous_weight_integrable hΩ hb hReg hfi)
    change N x-H x=(∫y in Ω,(χ y*canonicalGreen hΩ hb hgraph (x,y))*f y)
    rw [hNe (hclR hx)]
    rw [← indicator_weighted_integral hΩ.measurableSet χ f
      (fun y=>canonicalGreen hΩ hb hgraph (x,y))]
    rw [show (fun y=>g y*canonicalGreen hΩ hb hgraph (x,y))=
        (fun y=>g y*(-(2*Real.pi)⁻¹*Real.log ‖x-y‖)-g y*regularPartJoint hΩ hb hgraph (x,y)) from by
          funext y; simp only [canonicalGreen]; ring]
    rw [integral_sub hNat hRi,indicator_weighted_integral hΩ.measurableSet χ f
      (fun y=>regularPartJoint hΩ hb hgraph (x,y))]
    rfl
  exact (hN.contDiffOn.sub hH).congr (fun x hx=>(he hx).symm)

/-- The literal integral has pointwise zero boundary values. -/
theorem localized_canonicalGreen_zero_frontier {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (χ f : E → ℝ) {x : E} (hx : x∈frontier Ω) :
    (∫y in Ω,(χ y*canonicalGreen hΩ hb hgraph (x,y))*f y)=0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
  have hz : canonicalGreen hΩ hb hgraph (x,y)=0 := by
    simp only [canonicalGreen,regularPartJoint_eq_greenRegularPart hΩ hb hgraph hy,
      (greenRegularPart_spec hΩ hb hgraph y hy).2.2.1 hx,one_div,Real.log_inv,sub_self]
  rw [hz]
  simp

/-- Every continuous actual weak solution agrees with the literal canonical
Green integral at every point of the full original closure. -/
theorem continuous_solution_eq_localized_canonicalGreen {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (χ : E → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ⊆Ω)
    {f : E → ℝ} (hf : AEStronglyMeasurable f (volume.restrict Ω))
    {M : ℝ} (hM : 0≤M) (hbound : ∀ᵐx∂volume.restrict Ω,|f x|≤M)
    {P : E → ℝ} (hP : IsH01Poisson Ω (fun y=>χ y*f y) P)
    (hPc : ContinuousOn P (closure Ω)) :
    EqOn P (fun x=>∫y in Ω,(χ y*canonicalGreen hΩ hb hgraph (x,y))*f y) (closure Ω) :=
  continuous_weak_representatives_unique_on_closure hΩ hPc
    (localized_canonicalGreen_contDiffOn hΩ hb hgraph χ hχ hc hs hf hM hbound).continuousOn
    (weak_solution_ae_localized_canonicalGreen hΩ hb hgraph χ hχ hc hs hf hM hbound hP)
    EventuallyEq.rfl

end RadialPower.SignedGreen
