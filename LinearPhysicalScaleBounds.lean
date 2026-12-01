import ResidualGlobalPotential
import ResidualWeightFacts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped BigOperators
namespace RadialPower.ProjectedLinear
open Residual ProjectionCell
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The common concentration exponent cancels exactly in the physical scale ratio. -/
theorem physical_scale_sq_ratio {t e f E : ℝ} (he : |e| ≤ E) (hf : |f| ≤ E) :
    (Real.exp (-(t+e)))^2 / (Real.exp (-(t+f)))^2 ≤ Real.exp (4*E) := by
  rw [←Real.exp_nat_mul, ←Real.exp_nat_mul, ←Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have he' := (abs_le.mp he).1
  have hf' := (abs_le.mp hf).2
  norm_num
  linarith

theorem physical_scale_sq_bound {p κ e E : ℝ} (hp : 0 ≤ p) (hκ : 0 < κ)
    (he : |e| ≤ E) : (Real.exp (-(p*concentrationRate κ+e)))^2 ≤ Real.exp (2*E) := by
  have hl : 0 ≤ concentrationRate κ := by dsimp [concentrationRate]; positivity
  rw [←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have he' := (abs_le.mp he).1
  norm_num
  nlinarith [mul_nonneg hp hl]

theorem scaledBubbleWeight_le_inverse_square {σ δ : ℝ} (hσ : 0 ≤ 2+σ)
    (hδ : 0 < δ) (ξ x : Plane) : scaledBubbleWeight σ δ ξ x ≤ 1/δ^2 := by
  have hb : 1 ≤ 1+‖x-ξ‖/δ := le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hδ.le)
  have he : 1 ≤ (1+‖x-ξ‖/δ)^(2+σ) := Real.one_le_rpow hb hσ
  exact one_div_le_one_div_of_le (sq_pos_of_pos hδ)
    (by simpa using mul_le_mul_of_nonneg_left he (sq_nonneg δ))

theorem potentialBubbleTail_le_inverse_square {m δ : ℝ} (hm : 0 ≤ m)
    (hδ : 0 < δ) (ξ x : Plane) : potentialBubbleTail m δ ξ x ≤ 1/δ^2 := by
  have hb : 1 ≤ 1+‖x-ξ‖/δ := le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hδ.le)
  have he : (1+‖x-ξ‖/δ)^(-m) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hb (neg_nonpos.mpr hm)
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1/δ^2)).trans_eq (mul_one _)

/-- A single uniform constant controls the actual weight on every rescaled plane. -/
theorem actual_rescaled_weight_bound {n : ℕ} {p κ E σ : ℝ}
    (hp : 0 ≤ p) (hκ : 0 < κ) (hσ : 0 ≤ 2+σ)
    (ell : Fin n → ℝ) (hell : ∀j, |ell j| ≤ E) (ξ : Fin n → Plane)
    (i : Fin n) (x : Plane) :
    let δ := fun j => Real.exp (-(p*concentrationRate κ+ell j))
    (δ i)^2*residualWeight σ δ ξ x ≤ Real.exp (2*E)+n*Real.exp (4*E) := by
  dsimp only
  let δ := fun j => Real.exp (-(p*concentrationRate κ+ell j))
  have hd (j : Fin n) : 0 < δ j := Real.exp_pos _
  have hi := physical_scale_sq_bound hp hκ (hell i)
  have ht (j : Fin n) : (δ i)^2*scaledBubbleWeight σ (δ j) (ξ j) x ≤ Real.exp (4*E) := by
    calc
      _ ≤ (δ i)^2*(1/(δ j)^2) := mul_le_mul_of_nonneg_left
        (scaledBubbleWeight_le_inverse_square hσ (hd j) (ξ j) x) (sq_nonneg _)
      _ = (δ i)^2/(δ j)^2 := by ring
      _ ≤ _ := physical_scale_sq_ratio (hell i) (hell j)
  change (δ i)^2*(1+∑j,scaledBubbleWeight σ (δ j) (ξ j) x) ≤ _
  rw [mul_add,mul_one,Finset.mul_sum]
  exact add_le_add hi (by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => ht j))

theorem actual_rescaled_bubble_sum_bound {n : ℕ} {p κ E m : ℝ}
    (hm : 0 ≤ m) (ell : Fin n → ℝ) (hell : ∀j, |ell j| ≤ E)
    (ξ : Fin n → Plane) (i : Fin n) (x : Plane) :
    let δ := fun j => Real.exp (-(p*concentrationRate κ+ell j))
    (δ i)^2*(∑j,potentialBubbleTail m (δ j) (ξ j) x) ≤ n*Real.exp (4*E) := by
  dsimp only
  rw [Finset.mul_sum]
  have ht (j : Fin n) :
      (Real.exp (-(p*concentrationRate κ+ell i)))^2 *
        potentialBubbleTail m (Real.exp (-(p*concentrationRate κ+ell j))) (ξ j) x ≤ Real.exp (4*E) := by
    calc
      _ ≤ (Real.exp (-(p*concentrationRate κ+ell i)))^2 *
          (1/(Real.exp (-(p*concentrationRate κ+ell j)))^2) :=
        mul_le_mul_of_nonneg_left (potentialBubbleTail_le_inverse_square hm (Real.exp_pos _) _ _) (sq_nonneg _)
      _ = _ / (Real.exp (-(p*concentrationRate κ+ell j)))^2 := by ring
      _ ≤ _ := physical_scale_sq_ratio (hell i) (hell j)
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => ht j)

end RadialPower.ProjectedLinear
