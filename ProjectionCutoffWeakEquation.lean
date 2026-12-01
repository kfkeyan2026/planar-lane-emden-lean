import ProjectionCutoffForcingL2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal
noncomputable section
namespace RadialPower.ProjectionBoundaryGeometry

theorem cutoff_flux_smooth_equation {Ω T : Set EuclideanPlane}
    (hΩ : IsOpen Ω) (hT : IsOpen T)
    {A : EuclideanPlane → EuclideanPlane →L[ℝ] EuclideanPlane} (hA : Continuous A)
    {M : ℝ} (hM : 0 ≤ M) (hbA : ∀ x, ‖A x‖ ≤ M)
    {u f η : EuclideanPlane → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (hf : MemLp f 2 (volume.restrict Ω))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hc : HasCompactSupport η)
    (hdom : ∀ x ∈ tsupport η, x ∈ Ω ↔ x ∈ T)
    (hweak : ∀ φ : EuclideanPlane → ℝ, DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, ⟪A x (w.weakGrad x),DeGiorgi.smoothGradField φ x⟫_ℝ) = ∫ x in Ω, f x*φ x) :
    ∀ φ : EuclideanPlane → ℝ, DeGiorgi.IsSmoothTestOn T φ →
      (∫ x in T, ⟪η x • A x (Ω.indicator w.weakGrad x),DeGiorgi.smoothGradField φ x⟫_ℝ) =
        ∫ x in T, cutoffForcing Ω A w.weakGrad f η x*φ x := by
  intro φ hφ
  have ht : DeGiorgi.IsSmoothTestOn Ω (fun x => η x*φ x) := by
    refine ⟨hη.mul hφ.1,hφ.2.1.mul_left,?_⟩
    intro x hx
    exact (hdom x (tsupport_mul_subset_left hx)).mpr (hφ.2.2 (tsupport_mul_subset_right hx))
  obtain ⟨_,hg,hK,hB⟩ := cutoff_forcing_whole_L2 hΩ hA hM hbA w.memLp hf w.weakGrad_memLp hη hc
  let K : EuclideanPlane → EuclideanPlane := fun x => η x • A x (Ω.indicator w.weakGrad x)
  let B : EuclideanPlane → ℝ := fun x => ⟪A x (Ω.indicator w.weakGrad x),DeGiorgi.smoothGradField η x⟫_ℝ
  let q : EuclideanPlane → ℝ := fun x => η x*Ω.indicator f x
  have hq : MemLp q 2 volume := by
    convert hg.add hB using 1
    funext x
    simp only [q,cutoffForcing,Pi.add_apply,sub_add_cancel]
  let wφΩ := compactC1Witness hΩ (hφ.1.of_le (by norm_cast)) hφ.2.1
  let wφT := DeGiorgi.smoothTestWitness hT hφ
  have hI1Ω : IntegrableOn (fun x => ⟪K x,DeGiorgi.smoothGradField φ x⟫_ℝ) Ω := by
    have hh := (hK.restrict Ω).norm.integrable_mul wφΩ.weakGrad_memLp.norm
    apply hh.mono' ((hK.restrict Ω).aestronglyMeasurable.inner wφΩ.weakGrad_memLp.aestronglyMeasurable)
    exact Eventually.of_forall (fun x => norm_inner_le_norm _ _)
  have hI2Ω : IntegrableOn (fun x => B x*φ x) Ω := (hB.restrict Ω).integrable_mul wφΩ.memLp
  have hI2T : IntegrableOn (fun x => B x*φ x) T := (hB.restrict T).integrable_mul wφT.memLp
  have hI3T : IntegrableOn (fun x => q x*φ x) T := (hq.restrict T).integrable_mul wφT.memLp
  have heq : (∫ x in Ω, ⟪K x,DeGiorgi.smoothGradField φ x⟫_ℝ) +
      (∫ x in Ω, B x*φ x) = ∫ x in Ω, q x*φ x := by
    rw [← integral_add hI1Ω hI2Ω]
    calc
      _ = ∫ x in Ω, ⟪A x (w.weakGrad x),DeGiorgi.smoothGradField (fun y => η y*φ y) x⟫_ℝ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
        rw [smoothGradField_mul (hη.differentiable (by simp)) (hφ.1.differentiable (by simp))]
        simp only [K,B,indicator_of_mem hx,inner_add_right,real_inner_smul_left,real_inner_smul_right]
        ring
      _ = ∫ x in Ω, f x*(η x*φ x) := hweak _ ht
      _ = ∫ x in Ω, q x*φ x := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
        simp only [q,indicator_of_mem hx]
        ring
  have hdz (x : EuclideanPlane) (hx : x ∉ tsupport η) : DeGiorgi.smoothGradField η x = 0 := by
    ext i
    simp only [DeGiorgi.smoothGradField,PiLp.toLp_apply,fderiv_of_notMem_tsupport ℝ hx,
      zero_apply,PiLp.zero_apply]
  have hz1 : ∀ x ∉ tsupport η, ⟪K x,DeGiorgi.smoothGradField φ x⟫_ℝ = 0 := by
    intro x hx
    simp only [K,image_eq_zero_of_notMem_tsupport hx,zero_smul,inner_zero_left]
  have hz2 : ∀ x ∉ tsupport η, B x*φ x = 0 := by
    intro x hx
    simp only [B,hdz x hx,inner_zero_right,zero_mul]
  have hz3 : ∀ x ∉ tsupport η, q x*φ x = 0 := by
    intro x hx
    simp only [q,image_eq_zero_of_notMem_tsupport hx,zero_mul]
  rw [cutoff_domain_integral_eq hΩ.measurableSet hT.measurableSet hdom hz1,
    cutoff_domain_integral_eq hΩ.measurableSet hT.measurableSet hdom hz2,
    cutoff_domain_integral_eq hΩ.measurableSet hT.measurableSet hdom hz3] at heq
  have hrhs : (∫ x in T, cutoffForcing Ω A w.weakGrad f η x*φ x) =
      (∫ x in T, q x*φ x) - ∫ x in T, B x*φ x := by
    simp only [cutoffForcing,sub_mul]
    exact integral_sub hI3T hI2T
  rw [hrhs]
  exact eq_sub_of_add_eq heq

end RadialPower.ProjectionBoundaryGeometry
