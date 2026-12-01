import LinearBarrierRadial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Set Filter InnerProductSpace
open scoped Topology

namespace PlanarPDE.KnownEntire

local notation "E" => EuclideanSpace ℝ (Fin 2)

open RadialPower.LinearBarrier

theorem polynomial_exterior_supersolution {A b : ℝ} (hA : 0 ≤ A) (hb : 2 < b) :
    ∃ σ R : ℝ, 0 < σ ∧ 2 ≤ R ∧ ∀ x : E, R ≤ ‖x‖ →
      ContDiffAt ℝ 2 (radialBracket σ 1 0) x ∧
      0 < radialBracket σ 1 0 x ∧ radialBracket σ 1 0 x ≤ 1 ∧
      A / (1 + ‖x‖)^b < -Laplacian.laplacian (radialBracket σ 1 0) x := by
  let σ : ℝ := (b - 2) / 2
  have hσ : 0 < σ := by
    dsimp [σ]
    linarith
  have hlimit :
      Tendsto (fun r : ℝ => A * r ^ (-σ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := A)).mul (tendsto_rpow_neg_atTop hσ)
  have hevent : ∀ᶠ r : ℝ in atTop, A * r ^ (-σ) < σ ^ 2 :=
    hlimit.eventually (gt_mem_nhds (sq_pos_of_pos hσ))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hevent
  refine ⟨σ, max 2 T, hσ, le_max_left _ _, ?_⟩
  intro x hx
  have hr2 : (2 : ℝ) ≤ ‖x‖ :=
    (le_max_left 2 T).trans hx
  have hr : 0 < ‖x‖ := by linarith
  have hr1 : (1 : ℝ) < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp hr
  have hsmall : A * ‖x‖ ^ (-σ) < σ ^ 2 :=
    hT ‖x‖ ((le_max_right 2 T).trans hx)
  have hbase : 1 / ‖x‖ < (1 : ℝ) :=
    (div_lt_one hr).mpr hr1
  have hpower : (1 / ‖x‖) ^ σ < (1 : ℝ) :=
    Real.rpow_lt_one (div_nonneg zero_le_one hr.le) hbase hσ
  have hpositive : 0 < radialBracket σ 1 0 x := by
    simpa only [radialBracket, sub_zero] using sub_pos.mpr hpower
  have hupper : radialBracket σ 1 0 x ≤ 1 :=
    (radialBracket_bounds hσ.le (by norm_num : (0 : ℝ) < 1)
      (ξ := (0 : E)) (x := x)
      (by simpa only [sub_zero] using hr1.le)).2
  refine ⟨radialBracket_contDiffAt (by norm_num) hx0, hpositive, hupper, ?_⟩
  have hexponent : -σ + (-2 - σ) = -b := by
    dsimp [σ]
    ring
  have hdecay :
      A / ‖x‖ ^ b < σ ^ 2 * ‖x‖ ^ (-2 - σ) := by
    calc
      A / ‖x‖ ^ b = A * ‖x‖ ^ (-b) := by
        rw [Real.rpow_neg hr.le, div_eq_mul_inv]
      _ = (A * ‖x‖ ^ (-σ)) * ‖x‖ ^ (-2 - σ) := by
        rw [mul_assoc, ← Real.rpow_add hr, hexponent]
      _ < σ ^ 2 * ‖x‖ ^ (-2 - σ) :=
        mul_lt_mul_of_pos_right hsmall
          (Real.rpow_pos_of_pos hr _)
  have hdenom : ‖x‖ ^ b ≤ (1 + ‖x‖) ^ b :=
    Real.rpow_le_rpow hr.le (by linarith) (by linarith)
  have hcomparison : A / (1 + ‖x‖) ^ b ≤ A / ‖x‖ ^ b :=
    div_le_div_of_nonneg_left hA (Real.rpow_pos_of_pos hr b) hdenom
  calc
    A / (1 + ‖x‖) ^ b ≤ A / ‖x‖ ^ b := hcomparison
    _ < σ ^ 2 * ‖x‖ ^ (-2 - σ) := hdecay
    _ = -Laplacian.laplacian (radialBracket σ 1 0) x := by
      simpa only [Real.one_rpow, mul_one, sub_zero] using
        (radialBracket_negative_laplacian (σ := σ) (a := 1)
          (ξ := (0 : E)) (x := x) (by norm_num) hx0).symm

end PlanarPDE.KnownEntire
