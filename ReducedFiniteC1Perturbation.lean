import ReducedGradientNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators
namespace RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem finite_coefficient_derivative_error {N:ℕ} (G:Fin N→E→ℝ)
    (a:Fin N→ℝ) (c:ℝ) {x:E} {D B:ℝ} (hD:0≤D) (_hB:0≤B)
    (hG:∀j,ContDiffAt ℝ 1 (G j) x)
    (hGb:∀j,‖fderiv ℝ (G j) x‖≤B) (ha:∀j,|a j-c|≤D) :
    ContDiffAt ℝ 1 (fun y=>∑j,a j*G j y) x ∧
    ContDiffAt ℝ 1 (fun y=>c*(∑j,G j y)) x ∧
    ‖fderiv ℝ (fun y=>∑j,a j*G j y) x-
      fderiv ℝ (fun y=>c*(∑j,G j y)) x‖≤(N:ℝ)*D*B := by
  have h₁:ContDiffAt ℝ 1 (fun y=>∑j,a j*G j y) x :=
    ContDiffAt.sum (fun j _=>contDiffAt_const.mul (hG j))
  have h₂:ContDiffAt ℝ 1 (fun y=>c*(∑j,G j y)) x :=
    contDiffAt_const.mul (ContDiffAt.sum (fun j _=>hG j))
  refine ⟨h₁,h₂,?_⟩
  have he:(fun y=>(∑j,a j*G j y)-c*(∑j,G j y))=
      (fun y=>∑j,(a j-c)*G j y) := by
    funext y
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib,sub_mul]
  rw [←fderiv_sub (h₁.differentiableAt (by norm_num))
    (h₂.differentiableAt (by norm_num))]
  change ‖fderiv ℝ (fun y=>(∑j,a j*G j y)-c*(∑j,G j y)) x‖≤_
  rw [he]
  rw [fderiv_fun_sum (fun j _=>
    (contDiffAt_const.mul (hG j)).differentiableAt (by norm_num))]
  calc
    _ ≤ ∑j,‖fderiv ℝ (fun y=>(a j-c)*G j y) x‖ := norm_sum_le _ _
    _ ≤ ∑j,D*B := by
      apply Finset.sum_le_sum
      intro j _
      rw [fderiv_const_mul ((hG j).differentiableAt (by norm_num)),norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (ha j) (hGb j) (norm_nonneg _) hD
    _ = _ := by simp [mul_assoc]

theorem derivative_error_triangle {f g h:E→ℝ} {x:E} {A B:ℝ}
    (hf:ContDiffAt ℝ 1 (fun y=>f y-g y) x)
    (hg:ContDiffAt ℝ 1 g x) (_hh:ContDiffAt ℝ 1 h x)
    (hA:‖fderiv ℝ (fun y=>f y-g y) x‖≤A)
    (hB:‖fderiv ℝ g x-fderiv ℝ h x‖≤B) :
    ContDiffAt ℝ 1 f x ∧
    ‖DeGiorgi.smoothGradField f x-DeGiorgi.smoothGradField h x‖≤A+B := by
  have hreg:ContDiffAt ℝ 1 f x := by
    have he:(fun y=>(f y-g y)+g y)=f := by funext y; ring
    exact he ▸ hf.add hg
  refine ⟨hreg,?_⟩
  rw [smoothGradField_sub_norm_eq_fderiv]
  have he:fderiv ℝ (fun y=>f y-g y) x=fderiv ℝ f x-fderiv ℝ g x :=
    fderiv_sub (hreg.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))
  rw [he] at hA
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hA hB)

end RadialPower.ReducedEquations
