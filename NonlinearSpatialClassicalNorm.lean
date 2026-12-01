import NonlinearSpatialClassicalSobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem lpNorm_le_of_ae_norm_le {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {Ω : Set E} {f : E → X} {g : E → Y}
    (hf : AEStronglyMeasurable f (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω))
    (hfg : ∀ᵐx ∂volume.restrict Ω, ‖f x‖ ≤ ‖g x‖) :
    lpNorm f 2 (volume.restrict Ω) ≤ lpNorm g 2 (volume.restrict Ω) := by
  rw [←toReal_eLpNorm hf,←toReal_eLpNorm hg.aestronglyMeasurable]
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hfg)

theorem classicalPartial_lpNorm_le {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℝ} (hf : ContDiffOn ℝ 1 f Ω)
    (h1 : MemLp (fderiv ℝ f) 2 (volume.restrict Ω)) (i : Fin 2) :
    lpNorm (classicalPartial f i) 2 (volume.restrict Ω) ≤
      lpNorm (fderiv ℝ f) 2 (volume.restrict Ω) :=
  lpNorm_le_of_ae_norm_le (classicalPartial_memLp hΩ hf h1 i).aestronglyMeasurable h1
    (Filter.Eventually.of_forall fun x => classicalPartial_norm_le f i x)

theorem classicalPartial_fderiv_lpNorm_le {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f Ω)
    (h2 : MemLp (fun x => iteratedFDeriv ℝ 2 f x) 2 (volume.restrict Ω)) (i : Fin 2) :
    lpNorm (fderiv ℝ (classicalPartial f i)) 2 (volume.restrict Ω) ≤
      lpNorm (fun x => iteratedFDeriv ℝ 2 f x) 2 (volume.restrict Ω) :=
  lpNorm_le_of_ae_norm_le
    (classicalPartial_fderiv_memLp hΩ hf h2 i).aestronglyMeasurable h2
    ((ae_restrict_mem hΩ.measurableSet).mono fun x hx =>
      classicalPartial_fderiv_norm_le ((hf x hx).contDiffAt (hΩ.mem_nhds hx)) i)

theorem classicalL2Witness_size_le {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) (h0 : MemLp f 2 (volume.restrict Ω))
    (h1 : MemLp (fderiv ℝ f) 2 (volume.restrict Ω)) :
    w12Size (classicalL2Witness hΩ hf h0 h1) ≤
      lpNorm f 2 (volume.restrict Ω)+2*lpNorm (fderiv ℝ f) 2 (volume.restrict Ω) := by
  have he0 : l2Size Ω f=lpNorm f 2 (volume.restrict Ω) := toReal_eLpNorm h0.aestronglyMeasurable
  have he (i : Fin 2) : l2Size Ω (classicalPartial f i)=
      lpNorm (classicalPartial f i) 2 (volume.restrict Ω) :=
    toReal_eLpNorm (classicalPartial_memLp hΩ hf h1 i).aestronglyMeasurable
  change l2Size Ω f+∑i : Fin 2,l2Size Ω (classicalPartial f i) ≤ _
  rw [he0]
  simp_rw [he]
  simp only [Fin.sum_univ_two]
  linarith [classicalPartial_lpNorm_le hΩ hf h1 0,classicalPartial_lpNorm_le hΩ hf h1 1]

/-- Quantitative real Sobolev norm, assembled from genuine first and second
weak derivative witnesses rather than a prescribed jet family. -/
theorem classicalSecondL2Witness_size_le {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f Ω) (h0 : MemLp f 2 (volume.restrict Ω))
    (h1 : MemLp (fderiv ℝ f) 2 (volume.restrict Ω))
    (h2 : MemLp (fun x => iteratedFDeriv ℝ 2 f x) 2 (volume.restrict Ω)) :
    w22Size (classicalL2Witness hΩ (hf.of_le (by norm_num)) h0 h1)
      (classicalSecondL2Witness hΩ hf h1 h2) ≤
      lpNorm f 2 (volume.restrict Ω)+4*lpNorm (fderiv ℝ f) 2 (volume.restrict Ω)+
        4*lpNorm (fun x => iteratedFDeriv ℝ 2 f x) 2 (volume.restrict Ω) := by
  have hv := classicalL2Witness_size_le hΩ (hf.of_le (by norm_num)) h0 h1
  have hd (i : Fin 2) : w12Size (classicalSecondL2Witness hΩ hf h1 h2 i) ≤
      lpNorm (fderiv ℝ f) 2 (volume.restrict Ω)+
        2*lpNorm (fun x => iteratedFDeriv ℝ 2 f x) 2 (volume.restrict Ω) := by
    have hi := classicalL2Witness_size_le hΩ (classicalPartial_contDiffOn hΩ hf i)
      (classicalPartial_memLp hΩ (hf.of_le (by norm_num)) h1 i)
      (classicalPartial_fderiv_memLp hΩ hf h2 i)
    exact hi.trans (add_le_add (classicalPartial_lpNorm_le hΩ (hf.of_le (by norm_num)) h1 i)
      (mul_le_mul_of_nonneg_left (classicalPartial_fderiv_lpNorm_le hΩ hf h2 i) (by norm_num)))
  unfold w22Size
  simp only [Fin.sum_univ_two]
  linarith [hd 0,hd 1]

end RadialPower.Residual.Spatial
