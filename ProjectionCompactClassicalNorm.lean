import ProjectionCompactHigherNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set MeasureTheory
open scoped Topology ENNReal BigOperators
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem compact_supported_continuous_uniform_l2Size_le {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (f : E → ℝ), Continuous f → tsupport f ⊆ K →
      ∀ M : ℝ, 0 ≤ M → (∀ x ∈ K, |f x| ≤ M) → l2Size Ω f ≤ C*M := by
  let g : E → ℝ := K.indicator (fun _ => (1 : ℝ))
  have hg : MemLp g 2 volume := memLp_indicator_const 2 hK.measurableSet 1 (Or.inr hK.measure_ne_top)
  let C : ℝ := (eLpNorm g 2 volume).toReal+1
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro Ω f hf hs M hM hb
  have hc : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) hs
  have hmem : MemLp f 2 (volume.restrict Ω) :=
    (hf.memLp_of_hasCompactSupport hc (μ := volume) (p := (2 : ℝ≥0∞))).restrict Ω
  have hgr : MemLp g 2 (volume.restrict Ω) := hg.mono_measure Measure.restrict_le_self
  have hpoint : ∀ x : E, ‖f x‖ ≤ M*‖g x‖ := by
    intro x
    by_cases hx : x ∈ K
    · simpa only [g,indicator_of_mem hx,Real.norm_eq_abs,abs_one,mul_one] using hb x hx
    · have hz : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
      simp only [hz,norm_zero,g,indicator_of_notMem hx,mul_zero,le_refl]
  have hnorm := l2Size_le_mul hmem hgr (Filter.Eventually.of_forall hpoint)
  have hvol : l2Size Ω g ≤ (eLpNorm g 2 volume).toReal :=
    ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_measure g Measure.restrict_le_self)
  have hbC : l2Size Ω g ≤ C := hvol.trans (by dsimp [C]; linarith)
  exact hnorm.trans ((mul_le_mul_of_nonneg_left hbC hM).trans_eq (mul_comm M C))

theorem compact_classical_C1_uniform_w12Size_le {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (_hΩ : IsOpen Ω) (f : E → ℝ),
      ContDiff ℝ 1 f → tsupport f ⊆ K → ∀ M : ℝ, 0 ≤ M →
      (∀ x ∈ K, |f x| ≤ M) →
      (∀ (i : Fin 2) (x : E), x ∈ K → |fderiv ℝ f x (EuclideanSpace.single i 1)| ≤ M) →
      ∀ w : DeGiorgi.MemW1pWitness 2 f Ω, w12Size w ≤ C*M := by
  obtain ⟨A,hA,hAb⟩ := compact_supported_continuous_uniform_l2Size_le hK
  refine ⟨3*A,by positivity,?_⟩
  intro Ω hΩ f hf hs M hM hb hd w
  have hc : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) hs
  let z := compactC1SobolevWitness hΩ hf hc
  rw [w12Size_witness_eq hΩ w z]
  have hv := hAb Ω f hf.continuous hs M hM hb
  have hp (i : Fin 2) := hAb Ω
    (fun x => fderiv ℝ f x (EuclideanSpace.single i 1))
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
    ((tsupport_fderiv_apply_subset ℝ _).trans hs) M hM (hd i)
  have h0 := hp 0
  have h1 := hp 1
  change l2Size Ω f+∑ i : Fin 2,l2Size Ω (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) ≤ _
  simp only [Fin.sum_univ_two]
  nlinarith

theorem compact_classical_C2_uniform_w22Size_le {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (_hΩ : IsOpen Ω) (f : E → ℝ),
      ContDiff ℝ 2 f → tsupport f ⊆ K → ∀ M : ℝ, 0 ≤ M →
      (∀ x ∈ K, |f x| ≤ M) →
      (∀ (i : Fin 2) (x : E), x ∈ K → |fderiv ℝ f x (EuclideanSpace.single i 1)| ≤ M) →
      (∀ (i j : Fin 2) (x : E), x ∈ K →
        |fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1)| ≤ M) →
      ∀ (w : DeGiorgi.MemW1pWitness 2 f Ω)
        (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω),
        w22Size w wd ≤ C*M := by
  obtain ⟨A,hA,hAb⟩ := compact_classical_C1_uniform_w12Size_le hK
  refine ⟨3*A,by positivity,?_⟩
  intro Ω hΩ f hf hs M hM hb hd hdd w wd
  have hc : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) hs
  let z := compactC1SobolevWitness hΩ (hf.of_le (by norm_num)) hc
  have hdi (i : Fin 2) : ContDiff ℝ 1 (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  let zd (i : Fin 2) := compactC1SobolevWitness hΩ (hdi i) (hc.fderiv_apply (𝕜 := ℝ) _)
  rw [w22Size_congr_ae hΩ w wd z zd (Filter.Eventually.of_forall (fun _ => rfl))]
  have hv := hAb Ω hΩ f (hf.of_le (by norm_num)) hs M hM hb hd z
  have hp (i : Fin 2) := hAb Ω hΩ
    (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) (hdi i)
    ((tsupport_fderiv_apply_subset ℝ _).trans hs) M hM (hd i) (hdd i) (zd i)
  have h0 := hp 0
  have h1 := hp 1
  unfold w22Size
  simp only [Fin.sum_univ_two]
  nlinarith

end RadialPower.ProjectionBoundaryRegularity
