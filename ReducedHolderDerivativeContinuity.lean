import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000

noncomputable section

open Set Filter Metric
open scoped Topology

namespace RadialPower.ReducedC1

theorem uniform_holder_difference_quotient_bound
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f d : ℝ → Y) {r A α : ℝ}
    (hA : 0 ≤ A) (hα : 0 < α)
    (hd : ∀ s ∈ Icc (0 : ℝ) r, HasDerivAt f (d s) s)
    (hH : ∀ s ∈ Icc (0 : ℝ) r, ‖d s - d 0‖ ≤ A * s ^ α)
    {h : ℝ} (hh : 0 < h) (hhr : h ≤ r) :
    ‖h⁻¹ • (f h - f 0) - d 0‖ ≤ A * h ^ α := by
  let g : ℝ → Y := fun s => f s - s • d 0
  have hg :
      ∀ s ∈ Icc (0 : ℝ) h,
        HasDerivWithinAt g (d s - d 0) (Icc (0 : ℝ) h) s := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) r :=
      ⟨hs.1, hs.2.trans hhr⟩
    have hder : HasDerivAt g (d s - d 0) s := by
      simpa only [g, Pi.sub_def, id_eq, one_smul] using
        (hd s hs').sub ((hasDerivAt_id s).smul_const (d 0))
    exact hder.hasDerivWithinAt
  have hbound :
      ∀ s ∈ Ico (0 : ℝ) h, ‖d s - d 0‖ ≤ A * h ^ α := by
    intro s hs
    exact (hH s ⟨hs.1, hs.2.le.trans hhr⟩).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hs.1 hs.2.le hα.le) hA)
  have hsegment : ‖g h - g 0‖ ≤ (A * h ^ α) * h := by
    simpa only [sub_zero] using
      norm_image_sub_le_of_norm_deriv_le_segment'
        hg hbound h ⟨hh.le, le_rfl⟩
  have heq :
      h⁻¹ • (g h - g 0) = h⁻¹ • (f h - f 0) - d 0 := by
    simp only [g, zero_smul, sub_zero, smul_sub, smul_smul,
      inv_mul_cancel₀ hh.ne', one_smul]
    abel
  calc
    ‖h⁻¹ • (f h - f 0) - d 0‖
        = ‖h⁻¹ • (g h - g 0)‖ := congrArg norm heq.symm
    _ = h⁻¹ * ‖g h - g 0‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    _ ≤ h⁻¹ * ((A * h ^ α) * h) :=
      mul_le_mul_of_nonneg_left hsegment (inv_nonneg.mpr hh.le)
    _ = A * h ^ α := by
      field_simp

theorem derivative_family_continuousAt_of_holder
    {T Y : Type*} [TopologicalSpace T]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F D : T → ℝ → Y) {t₀ : T} {S : Set T} (hS : S ∈ 𝓝 t₀)
    {r A α : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hα : 0 < α)
    (hF : ∀ s ∈ Icc (0 : ℝ) r, ContinuousAt (fun t => F t s) t₀)
    (hd : ∀ t ∈ S, ∀ s ∈ Icc (0 : ℝ) r,
      HasDerivAt (F t) (D t s) s)
    (hH : ∀ t ∈ S, ∀ s ∈ Icc (0 : ℝ) r,
      ‖D t s - D t 0‖ ≤ A * s ^ α) :
    ContinuousAt (fun t => D t 0) t₀ := by
  have ht₀ : t₀ ∈ S := mem_of_mem_nhds hS
  change Tendsto (fun t => D t 0) (𝓝 t₀) (𝓝 (D t₀ 0))
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hc : ContinuousAt (fun x : ℝ => A * x ^ α) 0 :=
    continuousAt_const.mul
      (Real.continuous_rpow_const hα.le).continuousAt
  obtain ⟨δ, hδ, hδbound⟩ :=
    Metric.continuousAt_iff.mp hc (ε / 4) (by positivity)
  let h : ℝ := min (r / 2) (δ / 2)
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  have hhr : h ≤ r := by
    have : h ≤ r / 2 := min_le_left _ _
    linarith
  have hhδ : dist h 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh]
    have : h ≤ δ / 2 := min_le_right _ _
    linarith
  have hsmall : A * h ^ α < ε / 4 := by
    have hb := hδbound hhδ
    have hz : (0 : ℝ) ^ α = 0 := Real.zero_rpow hα.ne'
    rw [Real.dist_eq, hz, mul_zero, sub_zero] at hb
    exact lt_of_le_of_lt (le_abs_self _) hb
  let Q : T → Y := fun t => h⁻¹ • (F t h - F t 0)
  have hQ : ContinuousAt Q t₀ := by
    exact ((hF h ⟨hh.le, hhr⟩).sub
      (hF 0 ⟨le_rfl, hr.le⟩)).const_smul h⁻¹
  have happrox : ∀ t ∈ S, ‖Q t - D t 0‖ ≤ A * h ^ α := by
    intro t ht
    exact uniform_holder_difference_quotient_bound
      (F t) (D t) hA hα (hd t ht) (hH t ht) hh hhr
  have hnear :
      ∀ᶠ t in 𝓝 t₀, dist (Q t) (Q t₀) < ε / 2 :=
    Metric.tendsto_nhds.mp hQ (ε / 2) (by positivity)
  filter_upwards [hS, hnear] with t ht hqt
  rw [dist_eq_norm] at hqt ⊢
  have hleft : ‖D t 0 - Q t‖ ≤ A * h ^ α := by
    rw [norm_sub_rev]
    exact happrox t ht
  have hright : ‖Q t₀ - D t₀ 0‖ ≤ A * h ^ α :=
    happrox t₀ ht₀
  have htriangle :
      ‖D t 0 - D t₀ 0‖ ≤
        ‖D t 0 - Q t‖ + (‖Q t - Q t₀‖ + ‖Q t₀ - D t₀ 0‖) := by
    have h₁ := dist_triangle (D t 0) (Q t) (D t₀ 0)
    have h₂ := dist_triangle (Q t) (Q t₀) (D t₀ 0)
    simp only [dist_eq_norm] at h₁ h₂
    linarith
  linarith

end RadialPower.ReducedC1
