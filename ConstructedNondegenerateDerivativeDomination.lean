import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open Filter
open scoped Topology

namespace RadialPower.ConstructedNondegenerate

theorem derivative_kernel_of_local_domination
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : X → Y} {c : X → Z} {a : X}
    {DF : X →L[ℝ] Y} {Dc : X →L[ℝ] Z}
    (hF : HasFDerivAt F DF a) (hc : HasFDerivAt c Dc a)
    (hF0 : F a = 0) (hc0 : c a = 0) {C : ℝ} (_hC : 0 ≤ C)
    (hbound : ∀ᶠ x in 𝓝 a, ‖F x‖ ≤ C * ‖c x‖) :
    ∀ v : X, Dc v = 0 → DF v = 0 := by
  intro v hv
  have hline : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
  have hFl : HasDerivAt (fun t : ℝ => F (a + t • v)) (DF v) 0 := by
    have hFbase : HasFDerivAt F DF (a + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hF
    convert! hFbase.comp_hasDerivAt 0 hline using 1
  have hcl : HasDerivAt (fun t : ℝ => c (a + t • v)) (Dc v) 0 := by
    have hcbase : HasFDerivAt c Dc (a + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hc
    convert! hcbase.comp_hasDerivAt 0 hline using 1
  have hFs :
      Tendsto (fun t : ℝ => t⁻¹ • F (a + t • v))
        (𝓝[≠] 0) (𝓝 (DF v)) := by
    simpa [hF0] using (hasDerivAt_iff_tendsto_slope_zero.mp hFl)
  have hcs :
      Tendsto (fun t : ℝ => t⁻¹ • c (a + t • v))
        (𝓝[≠] 0) (𝓝 (0 : Z)) := by
    simpa [hc0, hv] using (hasDerivAt_iff_tendsto_slope_zero.mp hcl)
  have ht :
      Tendsto (fun t : ℝ => a + t • v) (𝓝[≠] 0) (𝓝 a) := by
    simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hb :
      ∀ᶠ t : ℝ in 𝓝[≠] 0,
        ‖t⁻¹ • F (a + t • v)‖ ≤ C * ‖t⁻¹ • c (a + t • v)‖ := by
    filter_upwards [ht.eventually hbound] with t h
    calc
      ‖t⁻¹ • F (a + t • v)‖ = ‖t⁻¹‖ * ‖F (a + t • v)‖ :=
        norm_smul _ _
      _ ≤ ‖t⁻¹‖ * (C * ‖c (a + t • v)‖) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = C * ‖t⁻¹ • c (a + t • v)‖ := by
        rw [norm_smul]
        ring
  have hle : ‖DF v‖ ≤ C * ‖(0 : Z)‖ :=
    le_of_tendsto_of_tendsto hFs.norm (hcs.norm.const_mul C) hb
  exact norm_eq_zero.mp
    (le_antisymm (by simpa using hle) (norm_nonneg _))

theorem derivative_injective_of_local_domination
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : X → Y} {c : X → Z} {a : X}
    {DF : X →L[ℝ] Y} {Dc : X →L[ℝ] Z}
    (hF : HasFDerivAt F DF a) (hc : HasFDerivAt c Dc a)
    (hF0 : F a = 0) (hc0 : c a = 0) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ x in 𝓝 a, ‖F x‖ ≤ C * ‖c x‖)
    (hinj : Function.Injective DF) : Function.Injective Dc := by
  intro x y hxy
  have hcxy : Dc (x - y) = 0 := by
    simp only [map_sub, hxy, sub_self]
  have hFxy : DF (x - y) = 0 :=
    derivative_kernel_of_local_domination hF hc hF0 hc0 hC hbound
      (x - y) hcxy
  have hzero : x - y = 0 := hinj (by simpa using hFxy)
  exact sub_eq_zero.mp hzero

end RadialPower.ConstructedNondegenerate
