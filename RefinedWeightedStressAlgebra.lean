import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

namespace RadialPower.ReducedEquations

open scoped BigOperators

theorem weighted_pole_stress_algebra
    {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Finset ι) (a b : ℝ) (α β : ι → ℝ) (h : V) (g : ι → V) :
    (-a) • ((-b) • h + ∑ j ∈ S, β j • g j) +
      (-b) • ((-a) • h + ∑ j ∈ S, α j • g j) =
      (a * b) • ((2 : ℝ) • h) -
        ∑ j ∈ S, (a * β j + b * α j) • g j := by
  have hsum :
      (-a) • (∑ j ∈ S, β j • g j) +
        (-b) • (∑ j ∈ S, α j • g j) =
        -(∑ j ∈ S, (a * β j + b * α j) • g j) := by
    rw [Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul, smul_smul, ← add_smul, ← neg_smul]
    congr 1
    ring
  calc
    (-a) • ((-b) • h + ∑ j ∈ S, β j • g j) +
        (-b) • ((-a) • h + ∑ j ∈ S, α j • g j) =
        ((-a) * (-b) + (-b) * (-a)) • h +
          ((-a) • (∑ j ∈ S, β j • g j) +
            (-b) • (∑ j ∈ S, α j • g j)) := by
      simp only [smul_add, smul_smul, add_smul]
      abel
    _ = (a * b) • ((2 : ℝ) • h) +
          ((-a) • (∑ j ∈ S, β j • g j) +
            (-b) • (∑ j ∈ S, α j • g j)) := by
      rw [show (-a) * (-b) + (-b) * (-a) = (a * b) * 2 by ring,
        smul_smul]
    _ = (a * b) • ((2 : ℝ) • h) -
          ∑ j ∈ S, (a * β j + b * α j) • g j := by
      rw [hsum, sub_eq_add_neg]

theorem weighted_stress_normalize
    {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Finset ι) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (α β : ι → ℝ) (r : V) (g : ι → V) :
    (a * b)⁻¹ •
        ((a * b) • r - ∑ j ∈ S, (a * β j + b * α j) • g j) =
      r - ∑ j ∈ S, (α j / a + β j / b) • g j := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hcoeff (j : ι) :
      (a * b)⁻¹ * (a * β j + b * α j) =
        α j / a + β j / b := by
    simp only [mul_inv_rev, mul_add, div_eq_mul_inv]
    calc
      b⁻¹ * a⁻¹ * (a * β j) + b⁻¹ * a⁻¹ * (b * α j) =
          β j * b⁻¹ * (a⁻¹ * a) +
            α j * a⁻¹ * (b⁻¹ * b) := by
        ring
      _ = α j * a⁻¹ + β j * b⁻¹ := by
        rw [inv_mul_cancel₀ ha, inv_mul_cancel₀ hb]
        ring
  simp only [smul_sub, Finset.smul_sum, smul_smul,
    inv_mul_cancel₀ hab, one_smul, hcoeff]

end RadialPower.ReducedEquations
