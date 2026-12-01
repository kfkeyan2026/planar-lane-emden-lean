import NonlinearSpatialIncrementSobolev
import DifferentialGeometry.Analysis.InnerProductSpace.Laplacian
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators

namespace RadialPower.Residual.Spatial

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem compact_supported_memLp_lpNorm
    {Y : Type*} [NormedAddCommGroup Y] [SecondCountableTopology Y]
    {s : Set E} (hs : IsCompact s) {g : E → Y} (hg : Continuous g)
    (hz : ∀ x ∉ s, g x = 0) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x ∈ s, ‖g x‖ ≤ B) :
    MemLp g 2 volume ∧
      lpNorm g 2 volume ≤ B * (volume s).toReal ^ (1 / 2 : ℝ) := by
  let : IsFiniteMeasure (volume.restrict s) :=
    isFiniteMeasure_restrict.mpr hs.measure_lt_top.ne
  have hm : AEStronglyMeasurable g (volume.restrict s) :=
    hg.aestronglyMeasurable
  have hpoint : ∀ᵐ x ∂volume.restrict s, ‖g x‖ ≤ B :=
    (ae_restrict_mem hs.measurableSet).mono (fun x hx => hb x hx)
  have hmem : MemLp g 2 (volume.restrict s) :=
    MemLp.of_bound hm B hpoint
  have hnorm :
      lpNorm g 2 (volume.restrict s) ≤
        B * (volume s).toReal ^ (1 / 2 : ℝ) := by
    have hle :=
      lpNorm_le_of_ae_norm_le hm
        (memLp_const (μ := volume.restrict s) B)
        (hpoint.mono fun x hx => by
          simpa only [Real.norm_eq_abs, abs_of_nonneg hB] using hx)
    refine hle.trans_eq ?_
    rw [lpNorm_const' (by norm_num) (by norm_num)]
    simp only [Real.norm_eq_abs, abs_of_nonneg hB, ENNReal.toReal_ofNat,
      Measure.real, Measure.restrict_apply_univ, one_div]
  have hind : s.indicator g = g := by
    funext x
    by_cases hx : x ∈ s
    · simp [hx]
    · simp [hx, hz x hx]
  have heq :
      eLpNorm g 2 volume = eLpNorm g 2 (volume.restrict s) := by
    calc
      eLpNorm g 2 volume =
          eLpNorm (s.indicator g) 2 volume :=
        congrArg (fun f : E → Y => eLpNorm f 2 volume) hind.symm
      _ = eLpNorm g 2 (volume.restrict s) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hs.measurableSet
  have hnormeq :
      lpNorm g 2 volume = lpNorm g 2 (volume.restrict s) := by
    simpa only [toReal_eLpNorm hg.aestronglyMeasurable,
      toReal_eLpNorm hm] using
      congrArg (fun t : ℝ≥0∞ => t.toReal) heq
  constructor
  · rw [← hind]
    exact (memLp_indicator_iff_restrict hs.measurableSet).2 hmem
  · rw [hnormeq]
    exact hnorm

theorem fixed_cutoff_H2_data_uniform
    {U : Set E} {η : E → ℝ}
    (hU : IsOpen U) (hη : ContDiff ℝ 2 η)
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ U) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : E → ℝ) (a : ℝ),
        ContDiffOn ℝ 2 f U →
        0 ≤ a →
        (∀ x ∈ U,
          |f x| ≤ a ∧
          ‖fderiv ℝ f x‖ ≤ a ∧
          |Laplacian.laplacian f x| ≤ a) →
        ContDiff ℝ 2 (fun x => η x * f x) ∧
        HasCompactSupport (fun x => η x * f x) ∧
        MemLp (fun x => η x * f x) 2 volume ∧
        MemLp (fderiv ℝ (fun x => η x * f x)) 2 volume ∧
        MemLp (Laplacian.laplacian (fun x => η x * f x)) 2 volume ∧
        lpNorm (fun x => η x * f x) 2 volume +
          lpNorm (fderiv ℝ (fun x => η x * f x)) 2 volume +
          lpNorm (Laplacian.laplacian (fun x => η x * f x)) 2 volume
          ≤ C * a := by
  have hdη : Continuous (fderiv ℝ η) :=
    (hη.fderiv_right (m := 1) (by norm_num)).continuous
  have hlη : Continuous (Laplacian.laplacian η) :=
    continuous_iff_continuousAt.mpr
      (fun x => hη.contDiffAt.continuousAt_laplacian)
  obtain ⟨B₀, hB₀⟩ :=
    hc.isCompact.exists_bound_of_continuousOn hη.continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ :=
    hc.isCompact.exists_bound_of_continuousOn hdη.continuousOn
  obtain ⟨B₂, hB₂⟩ :=
    hc.isCompact.exists_bound_of_continuousOn hlη.continuousOn
  let K : ℝ := max 1 (max B₀ (max B₁ B₂))
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK₀ : B₀ ≤ K :=
    (le_max_left B₀ (max B₁ B₂)).trans (le_max_right _ _)
  have hK₁ : B₁ ≤ K :=
    (le_max_left B₁ B₂).trans
      ((le_max_right B₀ (max B₁ B₂)).trans (le_max_right _ _))
  have hK₂ : B₂ ≤ K :=
    (le_max_right B₁ B₂).trans
      ((le_max_right B₀ (max B₁ B₂)).trans (le_max_right _ _))
  let V : ℝ := (volume (tsupport η)).toReal ^ (1 / 2 : ℝ)
  have hV : 0 ≤ V := Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine ⟨7 * K * V + 1, by positivity, ?_⟩
  intro f a hf ha hbound
  let g : E → ℝ := fun x => η x * f x
  have hzero (x : E) (hx : x ∉ tsupport η) :
      g =ᶠ[𝓝 x] fun _ => 0 := by
    have hn : ∀ᶠ y in 𝓝 x, y ∉ tsupport η :=
      (isClosed_tsupport η).isOpen_compl.mem_nhds hx
    filter_upwards [hn] with y hy
    dsimp [g]
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hg : ContDiff ℝ 2 g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport η
    · exact hη.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds (hs hx)))
    · apply (contDiffAt_const :
        ContDiffAt ℝ 2 (fun _ : E => (0 : ℝ)) x).congr_of_eventuallyEq
      exact hzero x hx
  have hsupport : tsupport g ⊆ tsupport η :=
    tsupport_mul_subset_left
  have hcg : HasCompactSupport g :=
    hc.isCompact.of_isClosed_subset (isClosed_tsupport g) hsupport
  have hdz : ∀ x ∉ tsupport η, fderiv ℝ g x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    exact fun hm => hx (hsupport (tsupport_fderiv_subset ℝ (f := g) hm))
  have hlz : ∀ x ∉ tsupport η, Laplacian.laplacian g x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    exact fun hm =>
      hx (hsupport (DifferentialGeometry.Analysis.tsupport_laplacian_subset g hm))
  have hgb : ∀ x ∈ tsupport η, ‖g x‖ ≤ K * a := by
    intro x hx
    have hb := hbound x (hs hx)
    have he : ‖η x‖ ≤ K := (hB₀ x hx).trans hK₀
    have he' : |η x| ≤ K := by
      simpa only [Real.norm_eq_abs] using he
    dsimp [g]
    rw [abs_mul]
    exact mul_le_mul he' hb.1 (abs_nonneg _) hK.le
  have hdb : ∀ x ∈ tsupport η, ‖fderiv ℝ g x‖ ≤ 2 * K * a := by
    intro x hx
    have hfx := hf.contDiffAt (hU.mem_nhds (hs hx))
    have hb := hbound x (hs hx)
    have he : ‖η x‖ ≤ K := (hB₀ x hx).trans hK₀
    have hed : ‖fderiv ℝ η x‖ ≤ K := (hB₁ x hx).trans hK₁
    have hv : ‖f x‖ ≤ a := by simpa only [Real.norm_eq_abs] using hb.1
    have hd : ‖fderiv ℝ f x‖ ≤ a := hb.2.1
    have hp :
        ‖fderiv ℝ g x‖ ≤
          ‖η x‖ * ‖fderiv ℝ f x‖ +
            ‖f x‖ * ‖fderiv ℝ η x‖ := by
      dsimp [g]
      rw [fderiv_fun_mul
        (hη.contDiffAt.differentiableAt (by norm_num))
        (hfx.differentiableAt (by norm_num))]
      exact (norm_add_le _ _).trans
        (by simp only [norm_smul, Real.norm_eq_abs]; rfl)
    have h₁ := mul_le_mul he hd (norm_nonneg _) hK.le
    have h₂ := mul_le_mul hv hed (norm_nonneg _) ha
    nlinarith
  have hlb :
      ∀ x ∈ tsupport η, ‖Laplacian.laplacian g x‖ ≤ 4 * K * a := by
    intro x hx
    have hfx := hf.contDiffAt (hU.mem_nhds (hs hx))
    have hb := hbound x (hs hx)
    have he : ‖η x‖ ≤ K := (hB₀ x hx).trans hK₀
    have hed : ‖fderiv ℝ η x‖ ≤ K := (hB₁ x hx).trans hK₁
    have hel : ‖Laplacian.laplacian η x‖ ≤ K := (hB₂ x hx).trans hK₂
    have hv : ‖f x‖ ≤ a := by simpa only [Real.norm_eq_abs] using hb.1
    have hd : ‖fderiv ℝ f x‖ ≤ a := hb.2.1
    have hl : ‖Laplacian.laplacian f x‖ ≤ a := by
      simpa only [Real.norm_eq_abs] using hb.2.2
    have hp :
        ‖Laplacian.laplacian g x‖ ≤
          ‖η x‖ * ‖Laplacian.laplacian f x‖ +
            2 * ‖fderiv ℝ η x‖ * ‖fderiv ℝ f x‖ +
            ‖Laplacian.laplacian η x‖ * ‖f x‖ := by
      simpa only [g, smul_eq_mul] using
        hη.contDiffAt.norm_laplacian_fun_smul_le hfx
    have h₁ := mul_le_mul he hl (norm_nonneg _) hK.le
    have h₂ := mul_le_mul hed hd (norm_nonneg _) hK.le
    have h₃ := mul_le_mul hel hv (norm_nonneg _) hK.le
    nlinarith
  have hgz : ∀ x ∉ tsupport η, g x = 0 := by
    intro x hx
    dsimp [g]
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hdg : Continuous (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).continuous
  have hlg : Continuous (Laplacian.laplacian g) :=
    continuous_iff_continuousAt.mpr
      (fun x => hg.contDiffAt.continuousAt_laplacian)
  obtain ⟨hm₀, hn₀⟩ :=
    compact_supported_memLp_lpNorm hc.isCompact hg.continuous hgz
      (mul_nonneg hK.le ha) hgb
  obtain ⟨hm₁, hn₁⟩ :=
    compact_supported_memLp_lpNorm hc.isCompact hdg hdz
      (by positivity : 0 ≤ 2 * K * a) hdb
  obtain ⟨hm₂, hn₂⟩ :=
    compact_supported_memLp_lpNorm hc.isCompact hlg hlz
      (by positivity : 0 ≤ 4 * K * a) hlb
  refine ⟨hg, hcg, hm₀, hm₁, hm₂, ?_⟩
  change lpNorm g 2 volume + lpNorm (fderiv ℝ g) 2 volume +
    lpNorm (Laplacian.laplacian g) 2 volume ≤ (7 * K * V + 1) * a
  change lpNorm g 2 volume ≤ K * a * V at hn₀
  change lpNorm (fderiv ℝ g) 2 volume ≤ 2 * K * a * V at hn₁
  change lpNorm (Laplacian.laplacian g) 2 volume ≤ 4 * K * a * V at hn₂
  nlinarith

end RadialPower.Residual.Spatial
