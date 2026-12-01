import Mathlib

set_option autoImplicit false

noncomputable section

namespace RadialPower.Geometric

variable {X : Type*} {ι : Type*}

def centeredSum (S : Finset ι) (c : ι → ℝ) (f : ι → X → ℝ)
    (ξ x : X) : ℝ :=
  ∑ j ∈ S, c j * (f j x - f j ξ)

theorem centeredSum_center (S : Finset ι) (c : ι → ℝ)
    (f : ι → X → ℝ) (ξ : X) :
    centeredSum S c f ξ ξ = 0 := by
  simp [centeredSum]

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem centeredSum_C1_bound [Fintype ι]
    (S : Finset ι) (c : ι → ℝ) (f : ι → X → ℝ)
    (U : Set X) (ξ : X)
    (hs : IsOpen U) (hc : Convex ℝ U) (hξ : ξ ∈ U)
    (M : ι → ℝ) (hM : ∀ j ∈ S, 0 ≤ M j)
    (hf : ∀ j ∈ S, ∀ x ∈ U, ContDiffAt ℝ 1 (f j) x)
    (hd : ∀ j ∈ S, ∀ x ∈ U, ‖fderiv ℝ (f j) x‖ ≤ M j) :
    ∀ x ∈ U,
      ContDiffAt ℝ 1 (centeredSum S c f ξ) x ∧
      ‖fderiv ℝ (centeredSum S c f ξ) x‖ ≤
        ∑ j ∈ S, |c j| * M j ∧
      |centeredSum S c f ξ x| ≤
        (∑ j ∈ S, |c j| * M j) * ‖x - ξ‖ := by
  have _hopen : IsOpen U := hs
  have hC1 :
      ∀ x ∈ U, ContDiffAt ℝ 1 (centeredSum S c f ξ) x := by
    intro x hx
    unfold centeredSum
    exact ContDiffAt.sum fun j hj =>
      ((hf j hj x hx).sub contDiffAt_const).const_smul (c j)
  have heq :
      (∑ j ∈ S, c j • (fun y : X => f j y - f j ξ)) =
        centeredSum S c f ξ := by
    funext y
    simp [centeredSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hbound :
      ∀ x ∈ U,
        ‖fderiv ℝ (centeredSum S c f ξ) x‖ ≤
          ∑ j ∈ S, |c j| * M j := by
    intro x hx
    have hsum :
        HasFDerivAt
          (∑ j ∈ S, c j • (fun y : X => f j y - f j ξ))
          (∑ j ∈ S, c j • fderiv ℝ (f j) x) x :=
      HasFDerivAt.sum fun j hj =>
        (((hf j hj x hx).differentiableAt (by norm_num)).hasFDerivAt.sub_const
          (f j ξ)).const_smul (c j)
    have hderiv :
        HasFDerivAt (centeredSum S c f ξ)
          (∑ j ∈ S, c j • fderiv ℝ (f j) x) x := by
      rw [heq] at hsum
      exact hsum
    rw [hderiv.fderiv]
    calc
      ‖∑ j ∈ S, c j • fderiv ℝ (f j) x‖
          ≤ ∑ j ∈ S, ‖c j • fderiv ℝ (f j) x‖ :=
        norm_sum_le _ _
      _ = ∑ j ∈ S, |c j| * ‖fderiv ℝ (f j) x‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j ∈ S, |c j| * M j := by
        exact Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (hd j hj x hx) (abs_nonneg (c j))
  have hconstant :
      0 ≤ ∑ j ∈ S, |c j| * M j :=
    Finset.sum_nonneg fun j hj => mul_nonneg (abs_nonneg (c j)) (hM j hj)
  intro x hx
  refine ⟨hC1 x hx, hbound x hx, ?_⟩
  have hmean :=
    hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun y hy => (hC1 y hy).differentiableAt (by norm_num))
      (fun y hy => hbound y hy) hξ hx
  simpa only [centeredSum_center, sub_zero, Real.norm_eq_abs,
    max_eq_left hconstant] using hmean

end RadialPower.Geometric
