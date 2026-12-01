import ReducedHolderDerivativeContinuity
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000

noncomputable section

open Set Filter Metric
open scoped Topology

namespace RadialPower.ReducedC1

theorem spatial_derivative_direction_joint_continuousAt
    {T E Y : Type*} [TopologicalSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : T → E → Y) (DF : T → E → (E →L[ℝ] Y))
    {t₀ : T} {x₀ : E} {S : Set T} (hS : S ∈ 𝓝 t₀)
    {r A α : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hα : 0 < α)
    (hF : ContinuousOn (fun z : T × E => F z.1 z.2)
      (S ×ˢ ball x₀ (2 * r)))
    (hd : ∀ t ∈ S, ∀ x ∈ ball x₀ (2 * r),
      HasFDerivAt (F t) (DF t x) x)
    (hH : ∀ t ∈ S, ∀ x ∈ ball x₀ (2 * r),
      ∀ y ∈ ball x₀ (2 * r),
      ‖DF t x - DF t y‖ ≤ A * (dist x y) ^ α)
    (v : E) (hv : ‖v‖ ≤ 1) :
    ContinuousAt (fun z : T × E => DF z.1 z.2 v) (t₀, x₀) := by
  have hdist (x : E) (s : ℝ) (hs : 0 ≤ s) :
      dist (x + s • v) x ≤ s := by
    calc
      dist (x + s • v) x = ‖s • v‖ := by
        simp [dist_eq_norm]
      _ = s * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
      _ ≤ s * 1 := mul_le_mul_of_nonneg_left hv hs
      _ = s := mul_one s
  have hshift (x : E) (hx : x ∈ ball x₀ r)
      (s : ℝ) (hs : s ∈ Icc (0 : ℝ) r) :
      x + s • v ∈ ball x₀ (2 * r) := by
    have hx' : dist x x₀ < r := mem_ball.mp hx
    have htri := dist_triangle (x + s • v) x x₀
    have hbound := hdist x s hs.1
    apply mem_ball.mpr
    linarith [hs.2]
  have hsmall :
      S ×ˢ ball x₀ r ∈ 𝓝 (t₀, x₀) := by
    have ht :
        (Prod.fst ⁻¹' S : Set (T × E)) ∈ 𝓝 (t₀, x₀) :=
      continuous_fst.continuousAt.preimage_mem_nhds hS
    have hx :
        (Prod.snd ⁻¹' ball x₀ r : Set (T × E)) ∈ 𝓝 (t₀, x₀) :=
      continuous_snd.continuousAt.preimage_mem_nhds
        (ball_mem_nhds x₀ hr)
    exact inter_mem ht hx
  have hlineF :
      ∀ s ∈ Icc (0 : ℝ) r,
        ContinuousAt (fun z : T × E => F z.1 (z.2 + s • v))
          (t₀, x₀) := by
    intro s hs
    have hx : x₀ + s • v ∈ ball x₀ (2 * r) :=
      hshift x₀ (mem_ball_self hr) s hs
    have hlarge :
        S ×ˢ ball x₀ (2 * r) ∈ 𝓝 (t₀, x₀ + s • v) := by
      have ht :
          (Prod.fst ⁻¹' S : Set (T × E)) ∈ 𝓝 (t₀, x₀ + s • v) :=
        continuous_fst.continuousAt.preimage_mem_nhds hS
      have hx' :
          (Prod.snd ⁻¹' ball x₀ (2 * r) : Set (T × E)) ∈
            𝓝 (t₀, x₀ + s • v) :=
        continuous_snd.continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds hx)
      exact inter_mem ht hx'
    have hc :
        ContinuousAt
          (fun z : T × E => (z.1, z.2 + s • v)) (t₀, x₀) :=
      (continuous_fst.prodMk
        (continuous_snd.add continuous_const)).continuousAt
    have hh :
        ContinuousAt (fun z : T × E => F z.1 z.2)
          (t₀, x₀ + s • v) :=
      hF.continuousAt hlarge
    simpa only [Function.comp_def] using
      (ContinuousAt.comp
        (f := fun z : T × E => (z.1, z.2 + s • v))
        (g := fun z : T × E => F z.1 z.2)
        (x := (t₀, x₀)) hh hc)
  have hlineD :
      ∀ z ∈ S ×ˢ ball x₀ r, ∀ s ∈ Icc (0 : ℝ) r,
        HasDerivAt
          (fun a : ℝ => F z.1 (z.2 + a • v))
          (DF z.1 (z.2 + s • v) v) s := by
    intro z hz s hs
    have hc : HasDerivAt (fun a : ℝ => z.2 + a • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add z.2
    simpa only [Function.comp_def] using
      (hd z.1 hz.1 (z.2 + s • v) (hshift z.2 hz.2 s hs)).comp_hasDerivAt s hc
  have hlineH :
      ∀ z ∈ S ×ˢ ball x₀ r, ∀ s ∈ Icc (0 : ℝ) r,
        ‖DF z.1 (z.2 + s • v) v -
          DF z.1 (z.2 + (0 : ℝ) • v) v‖ ≤ A * s ^ α := by
    intro z hz s hs
    have hx : z.2 ∈ ball x₀ (2 * r) := by
      apply mem_ball.mpr
      have hx' := mem_ball.mp hz.2
      linarith
    have hpow :
        (dist (z.2 + s • v) z.2) ^ α ≤ s ^ α :=
      Real.rpow_le_rpow (dist_nonneg) (hdist z.2 s hs.1) hα.le
    simpa only [zero_smul, add_zero] using
      (calc
        ‖DF z.1 (z.2 + s • v) v - DF z.1 z.2 v‖ =
            ‖(DF z.1 (z.2 + s • v) - DF z.1 z.2) v‖ := by
              rfl
        _ ≤ ‖DF z.1 (z.2 + s • v) - DF z.1 z.2‖ * ‖v‖ :=
          (DF z.1 (z.2 + s • v) - DF z.1 z.2).le_opNorm v
        _ ≤ ‖DF z.1 (z.2 + s • v) - DF z.1 z.2‖ * 1 :=
          mul_le_mul_of_nonneg_left hv (norm_nonneg _)
        _ = ‖DF z.1 (z.2 + s • v) - DF z.1 z.2‖ := mul_one _
        _ ≤ A * (dist (z.2 + s • v) z.2) ^ α :=
          hH z.1 hz.1 (z.2 + s • v) (hshift z.2 hz.2 s hs)
            z.2 hx
        _ ≤ A * s ^ α := mul_le_mul_of_nonneg_left hpow hA)
  simpa only [zero_smul, add_zero] using
    (derivative_family_continuousAt_of_holder
      (fun (z : T × E) (s : ℝ) => F z.1 (z.2 + s • v))
      (fun (z : T × E) (s : ℝ) => DF z.1 (z.2 + s • v) v)
      hsmall hr hA hα hlineF hlineD hlineH)

end RadialPower.ReducedC1
