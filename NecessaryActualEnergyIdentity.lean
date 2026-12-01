import NecessaryLocalSequence
import LinearPhysicalGramRescaling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section

namespace RadialPower.LocalDefects.PositiveLocalSequence

open RadialPower.LinearInverse
open Set Metric MeasureTheory

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {D : PlanarPDE.Domain}

theorem integral_ball_affine_scale (h : E → ℝ) (ξ : E)
    {δ : ℝ} (hδ : 0 < δ) (ρ : ℝ) :
    (∫ x in ball ξ ρ, h x) =
      δ ^ 2 * (∫ y in ball (0 : E) (ρ / δ), h (ξ + δ • y)) := by
  have hm (y : E) :
      ξ + δ • y ∈ ball ξ ρ ↔ y ∈ ball (0 : E) (ρ / δ) := by
    simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero,
      norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    rw [lt_div_iff₀ hδ, mul_comm]
  calc
    (∫ x in ball ξ ρ, h x) =
        ∫ x : E, (ball ξ ρ).indicator h x := by
      rw [integral_indicator measurableSet_ball]
    _ = δ ^ 2 *
        (∫ y : E, (ball ξ ρ).indicator h (ξ + δ • y)) :=
      plane_integral_affine_scale _ hδ ξ
    _ = δ ^ 2 *
        (∫ y : E, (ball (0 : E) (ρ / δ)).indicator
          (fun y => h (ξ + δ • y)) y) := by
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        by_cases hy : y ∈ ball (0 : E) (ρ / δ)
        · simp [hy, (hm y).mpr hy]
        · have hx : ξ + δ • y ∉ ball ξ ρ := by
            intro hx
            exact hy ((hm y).mp hx)
          simp [hy, hx]
    _ = δ ^ 2 *
        (∫ y in ball (0 : E) (ρ / δ), h (ξ + δ • y)) := by
      rw [integral_indicator measurableSet_ball]

theorem integral_ball_physical_power
    (w t : E → ℝ) (ξ : E) {δ a : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (ρ r : ℝ)
    (ht : ∀ y ∈ ball (0 : E) (ρ / δ), 0 < t y)
    (hw : ∀ y ∈ ball (0 : E) (ρ / δ),
      w (ξ + δ • y) = a * t y) :
    (∫ x in ball ξ ρ, (w x) ^ (r + 1)) =
      δ ^ 2 * (a ^ r * a) *
        (∫ y in ball (0 : E) (ρ / δ), t y * (t y) ^ r) := by
  rw [integral_ball_affine_scale _ ξ hδ ρ]
  have he :
      (∫ y in ball (0 : E) (ρ / δ),
        (w (ξ + δ • y)) ^ (r + 1)) =
      ∫ y in ball (0 : E) (ρ / δ),
        (a ^ r * a) * (t y * (t y) ^ r) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [hw y hy, Real.rpow_add (mul_pos ha (ht y hy)),
      Real.rpow_one, Real.mul_rpow ha.le (ht y hy).le]
    ring
  rw [he, integral_const_mul]
  ring

theorem actual_v_energy_identity (s : PositiveLocalSequence D) (n : ℕ) :
    s.p n *
        (∫ x in ball (s.ξ n) s.ρ,
          ((s.solution n).v x) ^ (s.p n + 1)) =
      (s.p n / s.q n) * s.A n * s.B n *
        (∫ y in ball (0 : E) (s.radius n),
          (1 + s.V n y / s.p n) * s.f n y) := by
  have hv (y : E) :
      (s.solution n).v (s.ξ n + s.δ n • y) =
        s.B n * (1 + s.V n y / s.p n) := by
    dsimp only [V]
    field_simp [(s.p_pos n).ne', (s.B_pos n).ne']
    ring
  have ht :
      ∀ y ∈ ball (0 : E) (s.ρ / s.δ n),
        0 < 1 + s.V n y / s.p n := by
    intro y hy
    exact (s.actual_normalized_pde n y
      (ball_subset_closedBall hy)).2.1
  have he := integral_ball_physical_power
    ((s.solution n).v) (fun y => 1 + s.V n y / s.p n)
    (s.ξ n) (s.δ_pos n) (s.B_pos n) s.ρ (s.p n)
    ht (fun y _ => hv y)
  change
    (∫ x in ball (s.ξ n) s.ρ,
      ((s.solution n).v x) ^ (s.p n + 1)) =
      (s.δ n) ^ 2 * ((s.B n) ^ (s.p n) * s.B n) *
        (∫ y in ball (0 : E) (s.radius n),
          (1 + s.V n y / s.p n) * s.f n y) at he
  have hb :
      (s.δ n) ^ 2 * s.q n * (s.B n) ^ (s.p n) = s.A n :=
    (div_eq_one_iff_eq (s.A_pos n).ne').mp (s.balance_u n)
  have hc :
      s.p n * ((s.δ n) ^ 2 * ((s.B n) ^ (s.p n) * s.B n)) =
        (s.p n / s.q n) * s.A n * s.B n := by
    rw [← hb]
    field_simp [(s.q_pos n).ne']
  rw [he, ← mul_assoc, hc]

theorem actual_u_energy_identity (s : PositiveLocalSequence D) (n : ℕ) :
    s.p n *
        (∫ x in ball (s.ξ n) s.ρ,
          ((s.solution n).u x) ^ (s.q n + 1)) =
      s.A n * s.B n *
        (∫ y in ball (0 : E) (s.radius n),
          (1 + s.U n y / s.q n) * s.g n y) := by
  have hu (y : E) :
      (s.solution n).u (s.ξ n + s.δ n • y) =
        s.A n * (1 + s.U n y / s.q n) := by
    dsimp only [U]
    field_simp [(s.q_pos n).ne', (s.A_pos n).ne']
    ring
  have ht :
      ∀ y ∈ ball (0 : E) (s.ρ / s.δ n),
        0 < 1 + s.U n y / s.q n := by
    intro y hy
    exact (s.actual_normalized_pde n y
      (ball_subset_closedBall hy)).1
  have he := integral_ball_physical_power
    ((s.solution n).u) (fun y => 1 + s.U n y / s.q n)
    (s.ξ n) (s.δ_pos n) (s.A_pos n) s.ρ (s.q n)
    ht (fun y _ => hu y)
  change
    (∫ x in ball (s.ξ n) s.ρ,
      ((s.solution n).u x) ^ (s.q n + 1)) =
      (s.δ n) ^ 2 * ((s.A n) ^ (s.q n) * s.A n) *
        (∫ y in ball (0 : E) (s.radius n),
          (1 + s.U n y / s.q n) * s.g n y) at he
  have hb :
      (s.δ n) ^ 2 * s.p n * (s.A n) ^ (s.q n) = s.B n :=
    (div_eq_one_iff_eq (s.B_pos n).ne').mp (s.balance_v n)
  have hc :
      s.p n * ((s.δ n) ^ 2 * ((s.A n) ^ (s.q n) * s.A n)) =
        s.A n * s.B n := by
    rw [← hb]
    ring
  rw [he, ← mul_assoc, hc]

end RadialPower.LocalDefects.PositiveLocalSequence
