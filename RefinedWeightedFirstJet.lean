import MatchingCoefficientJets

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
namespace RadialPower.Matching.C1Algebra
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A scalar first-jet error times a genuine vector C1 kernel. -/
theorem smul_first_jet_bound {f : X→ℝ} {g : X→Y} {x:X} {A B:ℝ}
    (hf:BoundAt f x A) (hg:DifferentiableAt ℝ g x)
    (hgv:‖g x‖≤B) (hgd:‖fderiv ℝ g x‖≤B) :
    DifferentiableAt ℝ (fun y=>f y • g y) x ∧
      ‖f x • g x‖+‖fderiv ℝ (fun y=>f y • g y) x‖≤3*A*B := by
  have hA:0≤A := (abs_nonneg _).trans hf.2.1
  have hv:‖f x • g x‖≤A*B := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hf.2.1 hgv (norm_nonneg _) hA
  have hd:‖fderiv ℝ (fun y=>f y • g y) x‖≤2*A*B := by
    rw [fderiv_fun_smul hf.1 hg]
    calc
      _ ≤ ‖f x • fderiv ℝ g x‖+‖(fderiv ℝ f x).smulRight (g x)‖ := norm_add_le _ _
      _ = |f x| * ‖fderiv ℝ g x‖+‖fderiv ℝ f x‖*‖g x‖ := by
        rw [norm_smul,Real.norm_eq_abs,ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ A*B+A*B := add_le_add
        (mul_le_mul hf.2.1 hgd (norm_nonneg _) hA)
        (mul_le_mul hf.2.2 hgv (norm_nonneg _) hA)
      _ = _ := by ring
  exact ⟨hf.1.smul hg,(add_le_add hv hd).trans_eq (by ring)⟩

/-- Finite weighted first jets are summed with their actual derivatives. -/
theorem finite_smul_first_jet_bound {ι:Type*} (S:Finset ι)
    (f:ι→X→ℝ) (g:ι→X→Y) (x:X) {A B:ℝ}
    (hf:∀i∈S,BoundAt (f i) x A)
    (hg:∀i∈S,DifferentiableAt ℝ (g i) x)
    (hgv:∀i∈S,‖g i x‖≤B) (hgd:∀i∈S,‖fderiv ℝ (g i) x‖≤B) :
    DifferentiableAt ℝ (fun y=>∑i∈S,f i y • g i y) x ∧
      ‖∑i∈S,f i x • g i x‖+
        ‖fderiv ℝ (fun y=>∑i∈S,f i y • g i y) x‖≤3*(S.card:ℝ)*A*B := by
  have hi i (hi:i∈S) := smul_first_jet_bound (hf i hi) (hg i hi) (hgv i hi) (hgd i hi)
  refine ⟨DifferentiableAt.fun_sum (fun i hiS=>(hi i hiS).1),?_⟩
  rw [fderiv_fun_sum (fun i hiS=>(hi i hiS).1)]
  calc
    _ ≤ (∑i∈S,‖f i x • g i x‖)+(∑i∈S,‖fderiv ℝ (fun y=>f i y • g i y) x‖) :=
      add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ = ∑i∈S,(‖f i x • g i x‖+‖fderiv ℝ (fun y=>f i y • g i y) x‖) := by
      rw [Finset.sum_add_distrib]
    _ ≤ ∑_i∈S,3*A*B := Finset.sum_le_sum (fun i hiS=>(hi i hiS).2)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

end RadialPower.Matching.C1Algebra

namespace RadialPower.ReducedEquations
variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- Exact cancellation of the zeroth and first weighted interaction terms. -/
theorem weighted_reduced_expansion_identity {ι:Type*} (S:Finset ι)
    (R:Y) (a b h:ι→ℝ) (G:ι→Y) (c d:ℝ) :
    (R-∑j∈S,(a j+b j) • G j)-(R-∑j∈S,(2:ℝ) • G j)+
      (c+d) • (∑j∈S,h j • G j) =
      -(∑j∈S,((a j-1-c*h j)+(b j-1-d*h j)) • G j) := by
  simp only [sub_smul,add_smul,two_smul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.smul_sum,smul_smul,one_smul,add_mul]
  module

end RadialPower.ReducedEquations
