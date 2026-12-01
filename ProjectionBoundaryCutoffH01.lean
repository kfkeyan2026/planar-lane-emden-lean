import ProjectionH01Closure
import ProjectionGraphCompactTests

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryGeometry

theorem supported_l2_approx_zero_extension {Ω : Set EuclideanPlane}
    (hΩ : MeasurableSet Ω) {f : ℕ → EuclideanPlane → ℝ} {u : EuclideanPlane → ℝ}
    (hzero : ∀ n x, x ∉ Ω → f n x = 0)
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x-u x) 2 (volume.restrict Ω))
      atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => f n x-Ω.indicator u x) 2 volume) atTop (𝓝 0) := by
  have he (n : ℕ) : (fun x => f n x-Ω.indicator u x) =
      Ω.indicator (fun x => f n x-u x) := by
    funext x
    by_cases hx : x ∈ Ω
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx,hzero n x hx,sub_self]
  simpa only [he,eLpNorm_indicator_eq_eLpNorm_restrict hΩ] using hlim

theorem l2_limit_restrict {f : ℕ → EuclideanPlane → ℝ} {T : Set EuclideanPlane}
    (hf : Tendsto (fun n => eLpNorm (f n) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict T)) atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf
    (fun _ => bot_le) (fun n => eLpNorm_restrict_le _ _ _ _)

/-- Actual smooth boundary cutoff and zero extension preserve the literal H01
condition on a target domain containing the cut-off part of the source domain.
This proves the new boundary condition instead of assuming it after restriction. -/
theorem smooth_cutoff_zero_extension_memH01 {Ω T : Set EuclideanPlane}
    (hΩ : IsOpen Ω) (hT : IsOpen T) {u η : EuclideanPlane → ℝ}
    (hu : DeGiorgi.MemH01 u Ω) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hb : ∀ x, |η x| ≤ C₀) (hdb : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁)
    (hs : tsupport η ∩ Ω ⊆ T) :
    DeGiorgi.MemH01 (fun x => η x*Ω.indicator u x) T := by
  obtain ⟨hum,w,φ,hφs,hφc,hφsub,hφf,hφg⟩ := hu
  have hu0 : DeGiorgi.MemH01 u Ω := ⟨hum,w,φ,hφs,hφc,hφsub,hφf,hφg⟩
  let wn : DeGiorgi.MemW1pWitness (ENNReal.ofReal (2 : ℝ)) u Ω := {
    memLp := by simpa using w.memLp
    weakGrad := w.weakGrad
    weakGrad_component_memLp := fun i => by simpa using w.weakGrad_component_memLp i
    isWeakGrad := w.isWeakGrad }
  let wez := DeGiorgi.zeroExtendMemW1pWitnessP hΩ (by norm_num : (1 : ℝ) < 2)
    (by simpa using hu0) wn
  let we : DeGiorgi.MemW1pWitness 2 (Ω.indicator u) univ := {
    memLp := by simpa using wez.memLp
    weakGrad := wez.weakGrad
    weakGrad_component_memLp := fun i => by simpa using wez.weakGrad_component_memLp i
    isWeakGrad := wez.isWeakGrad }
  let v := fun x => η x*Ω.indicator u x
  let wv := we.mulSmoothBoundedP (by norm_num : (1 : ENNReal) ≤ 2) isOpen_univ hη hC₀ hC₁ hb hdb
  let wT := wv.restrict hT (subset_univ T)
  let f : ℕ → EuclideanPlane → ℝ := fun n x => η x*φ n x
  have hfs (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (f n) := hη.mul (hφs n)
  have hfc (n : ℕ) : HasCompactSupport (f n) := (hφc n).mul_left
  have hfst (n : ℕ) : tsupport (f n) ⊆ T := by
    intro x hx
    exact hs ⟨tsupport_mul_subset_left hx,hφsub n (tsupport_mul_subset_right hx)⟩
  have hf01 (n : ℕ) : DeGiorgi.MemH01 (f n) T :=
    compactC1_memH01 hT ((hfs n).of_le (by norm_cast)) (hfc n) (hfst n)
  let wf (n : ℕ) := compactC1Witness hT ((hfs n).of_le (by norm_cast)) (hfc n)
  have huerr := supported_l2_approx_zero_extension hΩ.measurableSet
    (fun n x hx => image_eq_zero_of_notMem_tsupport (fun ht => hx (hφsub n ht))) hφf
  have hgerr (i : Fin 2) : Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1)-
        Ω.indicator (fun y => w.weakGrad y i) x) 2 volume) atTop (𝓝 0) := by
    apply supported_l2_approx_zero_extension hΩ.measurableSet _ (hφg i)
    intro n x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun ht => hx (hφsub n ht))]
    rfl
  have hfun : Tendsto (fun n => eLpNorm (fun x => f n x-v x) 2 (volume.restrict T)) atTop (𝓝 0) := by
    have hh := bounded_multiplier_eLpNorm_tendsto (μ := volume) (Eventually.of_forall hb) huerr
    apply l2_limit_restrict
    convert hh using 1
    funext n
    congr 1
    funext x
    dsimp only [f,v]
    ring
  have hgrad (i : Fin 2) : Tendsto (fun n => eLpNorm
      (fun x => (wf n).weakGrad x i-wT.weakGrad x i) 2 (volume.restrict T)) atTop (𝓝 0) := by
    let dη : EuclideanPlane → ℝ := fun x => fderiv ℝ η x (EuclideanSpace.single i 1)
    have hdη : ∀ x, |dη x| ≤ C₁ := by
      intro x
      calc
        _ ≤ ‖fderiv ℝ η x‖*‖(EuclideanSpace.single i 1 : EuclideanPlane)‖ := by
          simpa only [dη,Real.norm_eq_abs] using (fderiv ℝ η x).le_opNorm (EuclideanSpace.single i 1)
        _ ≤ C₁ := by simpa using hdb x
    have h1 := bounded_multiplier_eLpNorm_tendsto (μ := volume) (Eventually.of_forall hb) (hgerr i)
    have h2 := bounded_multiplier_eLpNorm_tendsto (μ := volume) (Eventually.of_forall hdη) huerr
    have hfmem (n : ℕ) : MemLp (fun x => φ n x-Ω.indicator u x) 2 volume := by
      have hwe : MemLp (Ω.indicator u) 2 volume := by simpa using we.memLp
      exact ((hφs n).continuous.memLp_of_hasCompactSupport (hφc n)).sub hwe
    have hgmem (n : ℕ) : MemLp (fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1)-
        Ω.indicator (fun y => w.weakGrad y i) x) 2 volume := by
      apply MemLp.sub
      · exact (((hφs n).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
          ((hφc n).fderiv_apply (𝕜 := ℝ) _)
      · exact (memLp_indicator_iff_restrict hΩ.measurableSet).2 (w.weakGrad_component_memLp i)
    have hh := eLpNorm_add_tendsto_zero
      (fun n => (bounded_multiplier_memLp hη.continuous.aestronglyMeasurable (Eventually.of_forall hb) (hgmem n)).aestronglyMeasurable)
      (fun n => (bounded_multiplier_memLp ((hη.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
        (Eventually.of_forall hdη) (hfmem n)).aestronglyMeasurable) h1 h2
    apply l2_limit_restrict
    convert hh using 1
    funext n
    congr 1
    funext x
    dsimp only [wf,compactC1Witness,DeGiorgi.smoothGradField,wT,
      DeGiorgi.MemW1pWitness.restrict,wv,DeGiorgi.MemW1pWitness.mulSmoothBoundedP,
      we,wez,wn,DeGiorgi.zeroExtendMemW1pWitnessP]
    change fderiv ℝ (fun y => η y*φ n y) x (EuclideanSpace.single i 1)-
      (η x*(Ω.indicator (fun y => w.weakGrad y i) x)+dη x*Ω.indicator u x) = _
    rw [fderiv_fun_mul (hη.differentiable (by simp) x) ((hφs n).differentiable (by simp) x)]
    simp only [add_apply,smul_apply,smul_eq_mul]
    dsimp only [dη]
    ring
  exact memH01_of_l2_witness_limit hT wT hf01 wf hfun hgrad

/-- Compact support supplies the actual cutoff and derivative bounds, so the
local boundary transfer has no extra analytic bound hypothesis. -/
theorem compact_smooth_cutoff_zero_extension_memH01 {Ω T : Set EuclideanPlane}
    (hΩ : IsOpen Ω) (hT : IsOpen T) {u η : EuclideanPlane → ℝ}
    (hu : DeGiorgi.MemH01 u Ω) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hc : HasCompactSupport η) (hs : tsupport η ∩ Ω ⊆ T) :
    DeGiorgi.MemH01 (fun x => η x*Ω.indicator u x) T := by
  obtain ⟨C₀,hC₀⟩ := (hc.isCompact_range hη.continuous).exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨C₁,hC₁⟩ := ((hc.fderiv ℝ).isCompact_range (hη.continuous_fderiv (by simp))).exists_bound_of_continuousOn
    continuous_id.continuousOn
  apply smooth_cutoff_zero_extension_memH01 hΩ hT hu hη
    (le_max_right C₀ 0) (le_max_right C₁ 0) _ _ hs
  · intro x
    have hb : |η x| ≤ C₀ := by simpa only [id_eq,Real.norm_eq_abs] using hC₀ (η x) ⟨x,rfl⟩
    exact hb.trans (le_max_left _ _)
  · intro x
    exact (hC₁ (fderiv ℝ η x) ⟨x,rfl⟩).trans (le_max_left _ _)

#print axioms smooth_cutoff_zero_extension_memH01
#print axioms compact_smooth_cutoff_zero_extension_memH01
end RadialPower.ProjectionBoundaryGeometry
