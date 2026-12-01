import RobinMinimumLocalizedPairing

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace PlanarPDE.RobinMinimum
open GreenQuotient RadialPower.SignedGreen RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine integrability of the localized canonical Green kernel at each
point of the original closure, including the logarithmic diagonal. -/
theorem localized_canonicalGreen_integrable {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (χ : E→ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ⊆Ω)
    {f : E→ℝ} (hf0 : MemLp f ∞ (volume.restrict Ω))
    {x : E} (hx : x∈closure Ω) :
    IntegrableOn (fun y=>canonicalGreen hΩ hb hgraph (x,y)*(χ y*f y)) Ω := by
  have hf := hf0.aestronglyMeasurable
  let M := (eLpNorm f ∞ (volume.restrict Ω)).toReal
  have hM : 0≤M := ENNReal.toReal_nonneg
  have hbound : ∀ᵐx∂volume.restrict Ω,|f x|≤M := memLp_top_ae_abs_bound hf0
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
  have hNat := (newton_minus_common_lifting_eq hc.isCompact (by norm_num : (0:ℝ)<1) hg hgs hgb x).1
  have hReg : ContinuousOn (fun y=>χ y*regularPartJoint hΩ hb hgraph (x,y)) (closure Ω) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((localized_regularPart_continuous hΩ hb hgraph Subset.rfl χ hχ hs).comp
        ((continuous_const : Continuous (fun _ : closure Ω=>(⟨x,hx⟩ : closure Ω))).prodMk continuous_id))
  have hRi := (integrable_indicator_weighted_iff hΩ.measurableSet χ f
    (fun y=>regularPartJoint hΩ hb hgraph (x,y))).mpr
      (original_continuous_weight_integrable hΩ hb hReg hfi)
  have hi : Integrable (fun y=>g y*canonicalGreen hΩ hb hgraph (x,y)) := by
    convert hNat.sub hRi using 1
    funext y
    simp only [canonicalGreen, Pi.sub_apply, g]
    ring
  have hi' := (integrable_indicator_weighted_iff hΩ.measurableSet χ f
    (fun y=>canonicalGreen hΩ hb hgraph (x,y))).mp hi
  convert hi' using 1
  funext y
  ring

end PlanarPDE.RobinMinimum

