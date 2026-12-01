import LinearLocalRescaling
import ResidualWeightFacts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open Set Metric InnerProductSpace
open scoped ContDiff

namespace RadialPower.SharpInverse

open ProjectedLinear Residual

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem compact_laplacian_scaled_weight {f : E → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hs : tsupport f ⊆ closedBall (0 : E) 2)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ ξ x : E,
      |Laplacian.laplacian (fun y : E => f (δ⁻¹ • (y - ξ))) x| ≤
        C * scaledBubbleWeight σ δ ξ x := by
  have hc : Continuous (Laplacian.laplacian f) :=
    continuous_iff_continuousAt.mpr
      (fun x => (hf.contDiffAt : ContDiffAt ℝ 2 f x).continuousAt_laplacian)
  have hk : IsCompact
      ((fun z : E => |Laplacian.laplacian f z|) '' closedBall (0 : E) 2) :=
    (isCompact_closedBall (0 : E) 2).image hc.abs
  obtain ⟨M, hM⟩ := hk.bddAbove
  let B : ℝ := max M 0 + 1
  have hB : 0 < B := by
    dsimp [B]
    linarith [le_max_right M 0]
  have hb (z : E) (hz : z ∈ closedBall (0 : E) 2) :
      |Laplacian.laplacian f z| ≤ B := by
    have hm := hM (Set.mem_image_of_mem
      (fun z : E => |Laplacian.laplacian f z|) hz)
    dsimp [B]
    linarith [le_max_left M 0]
  have hp : 0 ≤ (2 : ℝ) + σ := by linarith
  have hP : 0 < (3 : ℝ) ^ ((2 : ℝ) + σ) :=
    Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨B * (3 : ℝ) ^ ((2 : ℝ) + σ), mul_pos hB hP, ?_⟩
  intro δ hδ ξ x
  let z : E := δ⁻¹ • (x - ξ)
  have he :
      Laplacian.laplacian (fun y : E => f (δ⁻¹ • (y - ξ))) x =
        δ⁻¹ ^ 2 * Laplacian.laplacian f z := by
    have ht := laplacian_translate_rescale f (-(δ⁻¹ • ξ))
      (δ := δ⁻¹) (inv_ne_zero hδ.ne') x
    have hfun :
        (fun y : E => f (-(δ⁻¹ • ξ) + δ⁻¹ • y)) =
          (fun y : E => f (δ⁻¹ • (y - ξ))) := by
      funext y
      congr 1
      simp [sub_eq_add_neg, add_comm]
    rw [hfun] at ht
    simpa [z, smul_sub, sub_eq_add_neg, add_comm] using ht
  have hn : ‖z‖ = ‖x - ξ‖ / δ := by
    simp [z, norm_smul, Real.norm_eq_abs, abs_of_pos hδ,
      div_eq_mul_inv, mul_comm]
  by_cases hz : z ∈ closedBall (0 : E) 2
  · have hn2 : ‖z‖ ≤ 2 := by
      simpa only [mem_closedBall, dist_zero_right] using hz
    have hq0 : 0 < 1 + ‖x - ξ‖ / δ := by positivity
    have hq :
        (1 + ‖x - ξ‖ / δ) ^ ((2 : ℝ) + σ) ≤
          (3 : ℝ) ^ ((2 : ℝ) + σ) := by
      apply Real.rpow_le_rpow hq0.le _ hp
      rw [← hn]
      linarith
    have hprod :
        |Laplacian.laplacian f z| *
            (1 + ‖x - ξ‖ / δ) ^ ((2 : ℝ) + σ) ≤
          B * (3 : ℝ) ^ ((2 : ℝ) + σ) :=
      mul_le_mul (hb z hz) hq
        (Real.rpow_nonneg hq0.le _) hB.le
    rw [he, abs_mul, abs_of_nonneg (sq_nonneg _)]
    unfold scaledBubbleWeight
    rw [mul_one_div]
    apply (le_div_iff₀ (by positivity :
      0 < δ ^ 2 * (1 + ‖x - ξ‖ / δ) ^ ((2 : ℝ) + σ))).2
    calc
      (δ⁻¹ ^ 2 * |Laplacian.laplacian f z|) *
          (δ ^ 2 * (1 + ‖x - ξ‖ / δ) ^ ((2 : ℝ) + σ)) =
          |Laplacian.laplacian f z| *
            (1 + ‖x - ξ‖ / δ) ^ ((2 : ℝ) + σ) := by
              field_simp
      _ ≤ B * (3 : ℝ) ^ ((2 : ℝ) + σ) := hprod
  · have hzt : z ∉ tsupport (Laplacian.laplacian f) := by
      intro ht
      exact hz (hs
        (DifferentialGeometry.Analysis.tsupport_laplacian_subset f ht))
    have hz0 : Laplacian.laplacian f z = 0 :=
      image_eq_zero_of_notMem_tsupport hzt
    rw [he, hz0, mul_zero, abs_zero]
    exact mul_nonneg (mul_pos hB hP).le
      (scaledBubbleWeight_pos σ hδ ξ x).le

end RadialPower.SharpInverse
