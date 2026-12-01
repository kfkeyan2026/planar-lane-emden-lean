import ReducedC1ConfigurationNorm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff
namespace RadialPower.ReducedC1

/-- Full first jets of two actual remainder maps add in the native finite
configuration norm; the final bound controls the two separate suprema. -/
theorem configuration_remainder_sum_bound
    {X Y ι:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι]
    {K:Set X} {e h:X→ι→Y} {A B:ℝ} (hA:0≤A) (hB:0≤B)
    (he:∀x∈K,∀i,ContDiffAt ℝ 1 (fun y=>e y i) x)
    (hh:∀x∈K,∀i,ContDiffAt ℝ 1 (fun y=>h y i) x)
    (heb:∀x∈K,∀i,‖e x i‖+‖fderiv ℝ (fun y=>e y i) x‖≤A)
    (hhb:∀x∈K,∀i,‖h x i‖+‖fderiv ℝ (fun y=>h y i) x‖≤B) :
    let R:=fun y i=>e y i+h y i
    (∀x∈K,ContDiffAt ℝ 1 R x) ∧ configurationC1Error K R 0≤2*(A+B) := by
  intro R
  have hc x (hx:x∈K) i:ContDiffAt ℝ 1 (fun y=>R y i) x:=(he x hx i).add (hh x hx i)
  refine ⟨fun x hx=>contDiffAt_pi.mpr (hc x hx),?_⟩
  have hv x (hx:x∈K) i:‖R x i‖≤A+B:=by
    exact (norm_add_le _ _).trans (add_le_add
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (heb x hx i))
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (hhb x hx i)))
  have hd x (hx:x∈K) i:‖fderiv ℝ (fun y=>R y i) x‖≤A+B:=by
    rw [fderiv_fun_add ((he x hx i).differentiableAt (by norm_num))
      ((hh x hx i).differentiableAt (by norm_num))]
    exact (norm_add_le _ _).trans (add_le_add
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (heb x hx i))
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (hhb x hx i)))
  have hb:=configurationC1Error_bound_of_components (F:=R) (G:=0)
    (add_nonneg hA hB) (add_nonneg hA hB)
    (fun x hx i=>(hc x hx i).differentiableAt (by norm_num))
    (fun _ _ _=>differentiableAt_const 0)
    (fun x hx i=>by simpa only [Pi.zero_apply,sub_zero] using hv x hx i)
    (fun x hx i=>by simpa only [Pi.zero_apply,fderiv_const_apply,sub_zero] using hd x hx i)
  exact hb.trans_eq (by ring)

end RadialPower.ReducedC1
