import ProjectionH01Closure
import ProjectionWeakH01Tests

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal
noncomputable section
namespace RadialPower.ProjectionBoundaryGeometry

theorem vector_L2_pairing {μ : Measure EuclideanPlane}
    {F G : EuclideanPlane → EuclideanPlane} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    ⟪hF.toLp F,hG.toLp G⟫_ℝ = ∫ x, ⟪F x,G x⟫_ℝ ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hF,MemLp.coeFn_toLp hG] with x hx hy
  rw [hx,hy]

theorem bounded_continuous_clm_memLp {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {A : EuclideanPlane → EuclideanPlane →L[ℝ] EuclideanPlane} (hA : Continuous A)
    {M : ℝ} (hM : ∀ x ∈ Ω, ‖A x‖ ≤ M) {G : EuclideanPlane → EuclideanPlane}
    (hG : MemLp G 2 (volume.restrict Ω)) :
    MemLp (fun x => A x (G x)) 2 (volume.restrict Ω) := by
  have heval : Continuous (fun q : (EuclideanPlane →L[ℝ] EuclideanPlane) × EuclideanPlane => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  apply MemLp.of_le_mul (c := M) hG
    (heval.comp_aestronglyMeasurable₂ hA.aestronglyMeasurable hG.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  exact (A x).le_opNorm (G x) |>.trans (mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _))

/-- Genuine H01 density extends the actual bounded-CLM weak equation from
compact smooth tests to every H01 test, with true integrability on both sides. -/
theorem clm_l2_forcing_extends_to_h01 {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {A : EuclideanPlane → EuclideanPlane →L[ℝ] EuclideanPlane} (hA : Continuous A)
    {M : ℝ} (hM : ∀ x ∈ Ω, ‖A x‖ ≤ M)
    {f u : EuclideanPlane → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    (htest : ∀ φ : EuclideanPlane → ℝ, DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, ⟪A x (hu.weakGrad x),DeGiorgi.smoothGradField φ x⟫_ℝ) =
        ∫ x in Ω, f x*φ x) :
    ∀ v : EuclideanPlane → ℝ, DeGiorgi.MemH01 v Ω →
      ∀ hv : DeGiorgi.MemW1pWitness 2 v Ω,
        IntegrableOn (fun x => f x*v x) Ω ∧
        IntegrableOn (fun x => ⟪A x (hu.weakGrad x),hv.weakGrad x⟫_ℝ) Ω ∧
        (∫ x in Ω, ⟪A x (hu.weakGrad x),hv.weakGrad x⟫_ℝ) = ∫ x in Ω, f x*v x := by
  intro v hv0 hv
  have hAU := bounded_continuous_clm_memLp hΩ hA hM hu.weakGrad_memLp
  have hi : IntegrableOn (fun x => ⟪A x (hu.weakGrad x),hv.weakGrad x⟫_ℝ) Ω := by
    apply (hAU.norm.integrable_mul hv.weakGrad_memLp.norm).mono'
      (hAU.aestronglyMeasurable.inner hv.weakGrad_memLp.aestronglyMeasurable)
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
  have hleft : Tendsto (fun n => ∫ x in Ω, ⟪A x (hu.weakGrad x),(hw n).weakGrad x⟫_ℝ)
      atTop (𝓝 (∫ x in Ω, ⟪A x (hu.weakGrad x),hv.weakGrad x⟫_ℝ)) := by
    have hh := tendsto_const_nhds.inner (𝕜 := ℝ) hgrad
      (x := hAU.toLp (fun x => A x (hu.weakGrad x)))
    simpa only [vector_L2_pairing] using hh
  have hright : Tendsto (fun n => ∫ x in Ω, f x*φ n x) atTop (𝓝 (∫ x in Ω, f x*v x)) := by
    have hh := tendsto_const_nhds.inner (𝕜 := ℝ) hfun (x := hf.toLp f)
    simpa only [ProjectionWeak.scalar_L2_pairing] using hh
  have he (n : ℕ) : (∫ x in Ω, ⟪A x (hu.weakGrad x),(hw n).weakGrad x⟫_ℝ) =
      ∫ x in Ω, f x*φ n x := htest (φ n) (ht n)
  exact tendsto_nhds_unique hleft (hright.congr (fun n => (he n).symm))

end RadialPower.ProjectionBoundaryGeometry
