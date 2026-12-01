import UniqueReducedZeroConvex
import SignedGreenHolderTaylor

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

noncomputable section

open Set
open scoped Topology ContDiff

namespace RadialPower.ReducedEquations

theorem nondegenerate_zero_first_order_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) (G S F : E → E)
    (H : E ≃L[ℝ] E) {x₀ x : E} (hx₀ : x₀ ∈ K) (hx : x ∈ K)
    (hG : ∀ y ∈ K, DifferentiableAt ℝ G y)
    (hG₀ : G x₀ = 0) (hH : fderiv ℝ G x₀ = H.toContinuousLinearMap)
    (hsmall : ∀ y ∈ K,
      ‖H.symm.toContinuousLinearMap.comp (fderiv ℝ G y) -
        ContinuousLinearMap.id ℝ E‖ ≤ (1 / 2 : ℝ))
    {L Ls M A C p c : ℝ}
    (hL : 0 ≤ L) (hLs : 0 ≤ Ls) (hM : 0 ≤ M)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hp : 1 ≤ p) (hc : |c| ≤ C)
    (hDG : ∀ y ∈ K, ∀ z ∈ K,
      ‖fderiv ℝ G y - fderiv ℝ G z‖ ≤ L * ‖y-z‖)
    (hS : ∀ y ∈ K, ∀ z ∈ K, ‖S y-S z‖ ≤ Ls * ‖y-z‖)
    (hSx : ‖S x‖ ≤ M) (hzero : F x = 0)
    (hrem : ‖F x-G x+(c/p) • S x‖ ≤ A/p^2) :
    let B := 2*‖H.symm.toContinuousLinearMap‖*(C*M+A)
    ‖x-x₀‖ ≤ B/p ∧
      ‖x-x₀-(c/p) • H.symm (S x₀)‖ ≤
        (‖H.symm.toContinuousLinearMap‖*(L*B^2+C*Ls*B+A))/p^2 := by
  let N : ℝ := ‖H.symm.toContinuousLinearMap‖
  let B : ℝ := 2 * N * (C * M + A)
  let d : ℝ := ‖x - x₀‖
  change d ≤ B / p ∧
    ‖x - x₀ - (c / p) • H.symm (S x₀)‖ ≤
      (N * (L * B ^ 2 + C * Ls * B + A)) / p ^ 2

  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp0
  have hN : 0 ≤ N := norm_nonneg _
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hd : 0 ≤ d := norm_nonneg _
  have hcp : |c / p| ≤ C / p := by
    rw [abs_div, abs_of_pos hp0]
    exact div_le_div_of_nonneg_right hc hp0.le
  have hCp : 0 ≤ C / p := div_nonneg hC hp0.le
  have hfrac : A / p ^ 2 ≤ A / p := by
    apply (div_le_div_iff₀ hp2 hp0).2
    exact mul_le_mul_of_nonneg_left (by nlinarith : p ≤ p ^ 2) hA

  have hres :
      G x - (c / p) • S x =
        -(F x - G x + (c / p) • S x) := by
    rw [hzero]
    abel
  have hres_norm : ‖G x - (c / p) • S x‖ ≤ A / p ^ 2 := by
    rw [hres, norm_neg]
    exact hrem

  have hsmul : ‖(c / p) • S x‖ ≤ (C / p) * M := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hcp hSx (norm_nonneg _) hCp
  have hGnorm : ‖G x‖ ≤ (C * M + A) / p := by
    calc
      ‖G x‖ = ‖(G x - (c / p) • S x) + (c / p) • S x‖ := by
        congr 1
        abel
      _ ≤ ‖G x - (c / p) • S x‖ + ‖(c / p) • S x‖ :=
        norm_add_le _ _
      _ ≤ A / p ^ 2 + (C / p) * M := add_le_add hres_norm hsmul
      _ ≤ A / p + (C / p) * M := add_le_add hfrac le_rfl
      _ = (C * M + A) / p := by ring

  have hlower : (1 / 2 : ℝ) * d ≤ ‖H.symm (G x)‖ := by
    have ht :=
      (convex_normalized_derivative_lower_bound hK G H hG hsmall).1
        x hx x₀ hx₀
    simpa only [hG₀, sub_zero, d] using ht
  have hinv : ‖H.symm (G x)‖ ≤ N * ‖G x‖ :=
    H.symm.toContinuousLinearMap.le_opNorm (G x)
  have hloc : d ≤ B / p := by
    have ht : (1 / 2 : ℝ) * d ≤ N * ((C * M + A) / p) :=
      hlower.trans (hinv.trans (mul_le_mul_of_nonneg_left hGnorm hN))
    calc
      d = 2 * ((1 / 2 : ℝ) * d) := by ring
      _ ≤ 2 * (N * ((C * M + A) / p)) :=
        mul_le_mul_of_nonneg_left ht (by norm_num)
      _ = B / p := by dsimp [B]; ring

  have htaylor : ‖G x - H (x - x₀)‖ ≤ L * d ^ 2 := by
    have ht :=
      RadialPower.SignedGreen.holder_first_order_taylor
        hK (f := G) (D := fun y => fderiv ℝ G y)
        (fun y hy => (hG y hy).hasFDerivAt.hasFDerivWithinAt)
        hL (by norm_num : (0 : ℝ) ≤ 1)
        (by
          intro y hy z hz
          simpa only [Real.rpow_one] using hDG y hy z hz)
        hx₀ hx
    simp only [Real.rpow_one, hG₀, sub_zero, hH] at ht
    change ‖G x - H (x - x₀)‖ ≤ L * d * d at ht
    simpa only [pow_two, mul_assoc] using ht

  have hd2 : d ^ 2 ≤ (B / p) ^ 2 := by
    have hBp : 0 ≤ B / p := div_nonneg hB hp0.le
    nlinarith
  have hquad : L * d ^ 2 ≤ (L * B ^ 2) / p ^ 2 := by
    calc
      L * d ^ 2 ≤ L * (B / p) ^ 2 :=
        mul_le_mul_of_nonneg_left hd2 hL
      _ = (L * B ^ 2) / p ^ 2 := by
        field_simp [ne_of_gt hp0]

  have hSdiff :
      ‖(c / p) • (S x - S x₀)‖ ≤ (C / p) * (Ls * d) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hcp (hS x hx x₀ hx₀) (norm_nonneg _) hCp
  have hthird :
      (C / p) * (Ls * d) ≤ (C * Ls * B) / p ^ 2 := by
    calc
      (C / p) * (Ls * d) ≤ (C / p) * (Ls * (B / p)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hloc hLs) hCp
      _ = (C * Ls * B) / p ^ 2 := by
        field_simp [ne_of_gt hp0]

  have hforward :
      ‖H (x - x₀) - (c / p) • S x₀‖ ≤
        (L * B ^ 2 + C * Ls * B + A) / p ^ 2 := by
    have hreverse : ‖H (x - x₀) - G x‖ ≤ L * d ^ 2 := by
      rw [norm_sub_rev]
      exact htaylor
    calc
      ‖H (x - x₀) - (c / p) • S x₀‖ =
          ‖(H (x - x₀) - G x) + (G x - (c / p) • S x) +
            (c / p) • (S x - S x₀)‖ := by
        congr 1
        rw [smul_sub]
        abel
      _ ≤ ‖H (x - x₀) - G x‖ + ‖G x - (c / p) • S x‖ +
          ‖(c / p) • (S x - S x₀)‖ :=
        (norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ L * d ^ 2 + A / p ^ 2 + (C / p) * (Ls * d) :=
        add_le_add (add_le_add hreverse hres_norm) hSdiff
      _ ≤ (L * B ^ 2) / p ^ 2 + A / p ^ 2 +
          (C * Ls * B) / p ^ 2 :=
        add_le_add (add_le_add hquad le_rfl) hthird
      _ = (L * B ^ 2 + C * Ls * B + A) / p ^ 2 := by ring

  refine ⟨hloc, ?_⟩
  calc
    ‖x - x₀ - (c / p) • H.symm (S x₀)‖ =
        ‖H.symm.toContinuousLinearMap
          (H (x - x₀) - (c / p) • S x₀)‖ := by
      change ‖x - x₀ - (c / p) • H.symm (S x₀)‖ =
        ‖H.symm (H (x - x₀) - (c / p) • S x₀)‖
      rw [map_sub, map_smul, H.symm_apply_apply]
    _ ≤ N * ‖H (x - x₀) - (c / p) • S x₀‖ :=
      H.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ N * ((L * B ^ 2 + C * Ls * B + A) / p ^ 2) :=
      mul_le_mul_of_nonneg_left hforward hN
    _ = (N * (L * B ^ 2 + C * Ls * B + A)) / p ^ 2 := by ring

end RadialPower.ReducedEquations

end
