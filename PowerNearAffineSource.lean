import PowerNearProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
noncomputable section

namespace RadialPower

theorem iteratedFDeriv_positive_const_add
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (c : F) {n : ℕ} (hn : 1 ≤ n) :
    iteratedFDeriv ℝ n (fun x => c + f x) = iteratedFDeriv ℝ n f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  ext1 x
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
  have he : fderiv ℝ (fun x => c+f x) = fderiv ℝ f := funext (fun _ => fderiv_const_add c)
  rw [he]

theorem iterated_affine_product_geometric_bound (n : ℕ) (hn : 1 ≤ n)
    (p : ℝ×ℝ) {K : ℝ} (hK : 1 ≤ K) (hp : |p.1| ≤ K) (hq : |p.2| ≤ K) :
    ‖iteratedFDeriv ℝ n (fun q : ℝ×ℝ => 1+q.1*q.2) p‖ ≤ (2*K^2)^n := by
  rw [iteratedFDeriv_positive_const_add _ 1 hn]
  exact iterated_product_coordinates_geometric_bound n hn p hK hp hq

end RadialPower

#print axioms RadialPower.iteratedFDeriv_positive_const_add
#print axioms RadialPower.iterated_affine_product_geometric_bound
