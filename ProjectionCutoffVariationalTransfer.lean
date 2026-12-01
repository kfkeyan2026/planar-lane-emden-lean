import ProjectionCutoffWeakEquation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal
noncomputable section
namespace RadialPower.ProjectionBoundaryGeometry

/-- A genuine cutoff of an H01 weak solution has the actual localized weak
equation, with its vector and scalar forcing terms. The target zero trace is
proved through whole-space zero extension and smooth H01 approximation. -/
theorem compact_cutoff_variational_poisson_transfer {Ω T : Set EuclideanPlane}
    (hΩ : IsOpen Ω) (hT : IsOpen T)
    {A : EuclideanPlane → EuclideanPlane →L[ℝ] EuclideanPlane} (hA : Continuous A)
    {M : ℝ} (hbA : ∀ x, ‖A x‖ ≤ M)
    {u f η : EuclideanPlane → ℝ} (hu : DeGiorgi.MemH01 u Ω)
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (hf : MemLp f 2 (volume.restrict Ω))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hc : HasCompactSupport η)
    (hdom : ∀ x ∈ tsupport η, x ∈ Ω ↔ x ∈ T)
    (hweak : ∀ φ : EuclideanPlane → ℝ, DeGiorgi.MemH01 φ Ω →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ Ω,
      (∫ x in Ω, ⟪A x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) = ∫ x in Ω, f x*φ x) :
    DeGiorgi.MemH01 (fun x => η x*Ω.indicator u x) T ∧
    ∃ wv : DeGiorgi.MemW1pWitness 2 (fun x => η x*Ω.indicator u x) T,
      (∀ x, wv.weakGrad x = η x • Ω.indicator w.weakGrad x +
        Ω.indicator u x • DeGiorgi.smoothGradField η x) ∧
      MemLp (cutoffFlux Ω A u η) 2 volume ∧
      MemLp (cutoffForcing Ω A w.weakGrad f η) 2 volume ∧
      ∀ φ : EuclideanPlane → ℝ, DeGiorgi.MemH01 φ T →
        ∀ wφ : DeGiorgi.MemW1pWitness 2 φ T,
          IntegrableOn (fun x => ⟪A x (wv.weakGrad x),wφ.weakGrad x⟫_ℝ) T ∧
          IntegrableOn (fun x => ⟪cutoffFlux Ω A u η x,wφ.weakGrad x⟫_ℝ) T ∧
          IntegrableOn (fun x => cutoffForcing Ω A w.weakGrad f η x*φ x) T ∧
          (∫ x in T, ⟪A x (wv.weakGrad x),wφ.weakGrad x⟫_ℝ) =
            (∫ x in T, ⟪cutoffFlux Ω A u η x,wφ.weakGrad x⟫_ℝ) +
              ∫ x in T, cutoffForcing Ω A w.weakGrad f η x*φ x := by
  have hM : 0 ≤ M := (norm_nonneg (A 0)).trans (hbA 0)
  have hv0 := compact_smooth_cutoff_zero_extension_memH01 hΩ hT hu hη hc
    (fun x hx => (hdom x hx.1).mp hx.2)
  obtain ⟨C₀,C₁,_,hC₀,hC₁,_,hb,hdb,_⟩ := compact_smooth_cutoff_bounds hη hc
  let wv := cutoffZeroWitness hΩ hT hu w hη hC₀ hC₁ hb hdb
  have hvg := cutoffZeroWitness_gradient hΩ hT hu w hη hC₀ hC₁ hb hdb
  obtain ⟨hF,hg,hK,_⟩ := cutoff_forcing_whole_L2 hΩ hA hM hbA w.memLp hf w.weakGrad_memLp hη hc
  have hraw := cutoff_flux_smooth_equation hΩ hT hA hM hbA w hf hη hc hdom
    (fun φ ht => hweak φ
      (compactC1_memH01 hΩ (ht.1.of_le (by norm_cast)) ht.2.1 ht.2.2)
      (DeGiorgi.smoothTestWitness hΩ ht))
  have hall := flux_l2_forcing_extends_to_h01 hT (hK.restrict T) (hg.restrict T) hraw
  refine ⟨hv0,wv,hvg,hF,hg,?_⟩
  intro φ hφ wφ
  obtain ⟨hgi,hKi,heq⟩ := hall φ hφ wφ
  have hFi : IntegrableOn (fun x => ⟪cutoffFlux Ω A u η x,wφ.weakGrad x⟫_ℝ) T := by
    apply ((hF.restrict T).norm.integrable_mul wφ.weakGrad_memLp.norm).mono'
      ((hF.restrict T).aestronglyMeasurable.inner wφ.weakGrad_memLp.aestronglyMeasurable)
    exact Eventually.of_forall (fun x => norm_inner_le_norm _ _)
  have hpoint (x : EuclideanPlane) :
      ⟪A x (wv.weakGrad x),wφ.weakGrad x⟫_ℝ =
        ⟪η x • A x (Ω.indicator w.weakGrad x),wφ.weakGrad x⟫_ℝ +
          ⟪cutoffFlux Ω A u η x,wφ.weakGrad x⟫_ℝ := by
    rw [hvg x,map_add,map_smul,map_smul,inner_add_left]
    rfl
  have hAi : IntegrableOn (fun x => ⟪A x (wv.weakGrad x),wφ.weakGrad x⟫_ℝ) T :=
    (hKi.add hFi).congr (Eventually.of_forall (fun x => (hpoint x).symm))
  refine ⟨hAi,hFi,hgi,?_⟩
  calc
    _ = (∫ x in T, ⟪η x • A x (Ω.indicator w.weakGrad x),wφ.weakGrad x⟫_ℝ) +
        ∫ x in T, ⟪cutoffFlux Ω A u η x,wφ.weakGrad x⟫_ℝ := by
      simp_rw [hpoint]
      exact integral_add hKi hFi
    _ = _ := by rw [heq,add_comm]

end RadialPower.ProjectionBoundaryGeometry
