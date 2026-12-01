import Mathlib

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped Topology

namespace RadialPower.LinearInverse

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem local_zero_gives_shrinking_core_zero {I : Type*} [Fintype I]
    (δ : ℕ → I → ℝ) (hδ : ∀ n i, 0 < δ n i) (ξ : ℕ → I → E)
    (u v : ℕ → E → ℝ) (R : ℝ)
    (hu : ∀ i, TendstoUniformlyOn (fun n y => u n (ξ n i + δ n i • y))
      (fun _ => 0) atTop (closedBall 0 R))
    (hv : ∀ i, TendstoUniformlyOn (fun n y => v n (ξ n i + δ n i • y))
      (fun _ => 0) atTop (closedBall 0 R)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ i x, x ∈ closedBall (ξ n i) (R * δ n i) →
      |u n x| + |v n x| < ε := by
  intro ε hε
  have heu : ∀ i, ∀ᶠ n in atTop, ∀ y ∈ closedBall (0 : E) R,
      |u n (ξ n i + δ n i • y)| < ε / 2 := by
    intro i
    filter_upwards
      [Metric.tendstoUniformlyOn_iff.mp (hu i) (ε / 2) (half_pos hε)]
      with n hn
    intro y hy
    simpa only [Real.dist_eq, sub_zero, zero_sub, abs_neg] using hn y hy
  have hev : ∀ i, ∀ᶠ n in atTop, ∀ y ∈ closedBall (0 : E) R,
      |v n (ξ n i + δ n i • y)| < ε / 2 := by
    intro i
    filter_upwards
      [Metric.tendstoUniformlyOn_iff.mp (hv i) (ε / 2) (half_pos hε)]
      with n hn
    intro y hy
    simpa only [Real.dist_eq, sub_zero, zero_sub, abs_neg] using hn y hy
  filter_upwards [Filter.eventually_all.mpr heu, Filter.eventually_all.mpr hev]
    with n hnu hnv
  intro i x hx
  let y : E := (δ n i)⁻¹ • (x - ξ n i)
  have hxnorm : ‖x - ξ n i‖ ≤ R * δ n i := by
    simpa only [mem_closedBall, dist_eq_norm] using hx
  have hynorm : ‖y‖ ≤ R := by
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hδ n i)), ← div_eq_inv_mul]
    exact (div_le_iff₀ (hδ n i)).mpr hxnorm
  have hy : y ∈ closedBall (0 : E) R := by
    simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hynorm
  have haffine : ξ n i + δ n i • y = x := by
    dsimp [y]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (hδ n i)), one_smul]
    abel
  have hubound : |u n x| < ε / 2 := by
    simpa only [haffine] using hnu i y hy
  have hvbound : |v n x| < ε / 2 := by
    simpa only [haffine] using hnv i y hy
  linarith

end RadialPower.LinearInverse
