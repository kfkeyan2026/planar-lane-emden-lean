import ProjectionCLMVariationalDensity
import ProjectionBoundaryCutoffH01

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal
noncomputable section
namespace RadialPower.ProjectionBoundaryGeometry

theorem cutoff_domain_indicator_eq {Ω T : Set EuclideanPlane} {η : EuclideanPlane → ℝ}
    (he : ∀ x ∈ tsupport η, x ∈ Ω ↔ x ∈ T) {f : EuclideanPlane → ℝ}
    (hz : ∀ x ∉ tsupport η, f x = 0) : Ω.indicator f = T.indicator f := by
  funext x
  by_cases hs : x ∈ tsupport η
  · by_cases hx : x ∈ Ω
    · simp only [indicator_of_mem hx, indicator_of_mem ((he x hs).mp hx)]
    · simp only [indicator_of_notMem hx, indicator_of_notMem (mt (he x hs).mpr hx)]
  · by_cases hΩx : x ∈ Ω <;> by_cases hTx : x ∈ T <;>
      simp [hΩx,hTx,hz x hs]

theorem cutoff_domain_integrable_iff {Ω T : Set EuclideanPlane}
    (hΩ : MeasurableSet Ω) (hT : MeasurableSet T) {η : EuclideanPlane → ℝ}
    (he : ∀ x ∈ tsupport η, x ∈ Ω ↔ x ∈ T) {f : EuclideanPlane → ℝ}
    (hz : ∀ x ∉ tsupport η, f x = 0) : IntegrableOn f Ω ↔ IntegrableOn f T := by
  rw [← integrable_indicator_iff hΩ, cutoff_domain_indicator_eq he hz,
    integrable_indicator_iff hT]

theorem cutoff_domain_integral_eq {Ω T : Set EuclideanPlane}
    (hΩ : MeasurableSet Ω) (hT : MeasurableSet T) {η : EuclideanPlane → ℝ}
    (he : ∀ x ∈ tsupport η, x ∈ Ω ↔ x ∈ T) {f : EuclideanPlane → ℝ}
    (hz : ∀ x ∉ tsupport η, f x = 0) : (∫ x in Ω, f x) = ∫ x in T, f x := by
  rw [← integral_indicator hΩ, cutoff_domain_indicator_eq he hz, integral_indicator hT]

theorem smoothGradField_mul {f g : EuclideanPlane → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : EuclideanPlane) :
    DeGiorgi.smoothGradField (fun y => f y*g y) x =
      f x • DeGiorgi.smoothGradField g x + g x • DeGiorgi.smoothGradField f x := by
  ext i
  change fderiv ℝ (fun y => f y*g y) x (EuclideanSpace.single i 1) = _
  rw [fderiv_fun_mul (hf x) (hg x)]
  simp [DeGiorgi.smoothGradField]

theorem flux_l2_forcing_extends_to_h01 {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {H : EuclideanPlane → EuclideanPlane} (hH : MemLp H 2 (volume.restrict Ω))
    {f : EuclideanPlane → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (htest : ∀ φ : EuclideanPlane → ℝ, DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, ⟪H x,DeGiorgi.smoothGradField φ x⟫_ℝ) = ∫ x in Ω, f x*φ x) :
    ∀ v : EuclideanPlane → ℝ, DeGiorgi.MemH01 v Ω →
      ∀ hv : DeGiorgi.MemW1pWitness 2 v Ω,
        IntegrableOn (fun x => f x*v x) Ω ∧
        IntegrableOn (fun x => ⟪H x,hv.weakGrad x⟫_ℝ) Ω ∧
        (∫ x in Ω, ⟪H x,hv.weakGrad x⟫_ℝ) = ∫ x in Ω, f x*v x := by
  intro v hv0 hv
  have hi : IntegrableOn (fun x => ⟪H x,hv.weakGrad x⟫_ℝ) Ω := by
    apply (hH.norm.integrable_mul hv.weakGrad_memLp.norm).mono'
      (hH.aestronglyMeasurable.inner hv.weakGrad_memLp.aestronglyMeasurable)
    exact Eventually.of_forall (fun x => norm_inner_le_norm _ _)
  refine ⟨hf.integrable_mul hv.memLp,hi,?_⟩
  obtain ⟨φ,hφs,hφc,hφsub,hφfun,hφgrad⟩ := memH01_approx_with_witness hΩ hv0 hv
  let ht (n : ℕ) : DeGiorgi.IsSmoothTestOn Ω (φ n) := ⟨hφs n,hφc n,hφsub n⟩
  let hw (n : ℕ) := DeGiorgi.smoothTestWitness hΩ (ht n)
  have hfun : Tendsto (fun n => (hw n).memLp.toLp (φ n)) atTop (𝓝 (hv.memLp.toLp v)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (f := φ) (f_ℒp := fun n => (hw n).memLp)
      (f_lim := v) (f_lim_ℒp := hv.memLp)).2 hφfun
  have hgradvec : Tendsto (fun n => eLpNorm (fun x => (hw n).weakGrad x-hv.weakGrad x)
      2 (volume.restrict Ω)) atTop (𝓝 0) := by
    apply DeGiorgi.tendsto_eLpNorm_vector_of_componentwise
    · intro n i
      exact ((hw n).weakGrad_component_memLp i).sub (hv.weakGrad_component_memLp i)
    · intro i
      simpa only [hw,DeGiorgi.smoothTestWitness,DeGiorgi.smoothGradField,PiLp.toLp_apply]
        using hφgrad i
  have hgrad : Tendsto (fun n => (hw n).weakGrad_memLp.toLp (hw n).weakGrad)
      atTop (𝓝 (hv.weakGrad_memLp.toLp hv.weakGrad)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (f := fun n => (hw n).weakGrad)
      (f_ℒp := fun n => (hw n).weakGrad_memLp) (f_lim := hv.weakGrad)
      (f_lim_ℒp := hv.weakGrad_memLp)).2 hgradvec
  have hleft : Tendsto (fun n => ∫ x in Ω, ⟪H x,(hw n).weakGrad x⟫_ℝ)
      atTop (𝓝 (∫ x in Ω, ⟪H x,hv.weakGrad x⟫_ℝ)) := by
    have hh := tendsto_const_nhds.inner (𝕜 := ℝ) hgrad (x := hH.toLp H)
    simpa only [vector_L2_pairing] using hh
  have hright : Tendsto (fun n => ∫ x in Ω, f x*φ n x) atTop (𝓝 (∫ x in Ω, f x*v x)) := by
    have hh := tendsto_const_nhds.inner (𝕜 := ℝ) hfun (x := hf.toLp f)
    simpa only [ProjectionWeak.scalar_L2_pairing] using hh
  have he (n : ℕ) : (∫ x in Ω, ⟪H x,(hw n).weakGrad x⟫_ℝ) =
      ∫ x in Ω, f x*φ n x := htest (φ n) (ht n)
  exact tendsto_nhds_unique hleft (hright.congr (fun n => (he n).symm))

end RadialPower.ProjectionBoundaryGeometry
