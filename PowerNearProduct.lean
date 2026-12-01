import PowerNearCalculus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_iteratedFDeriv_linear_le (L : E →L[ℝ] F) (x : E) (n : ℕ)
    {K : ℝ} (hK : 0 ≤ K) (hv : ‖L x‖ ≤ K) (hL : ‖L‖ ≤ K) :
    ‖iteratedFDeriv ℝ n L x‖ ≤ K := by
  rcases n with _ | n
  · simpa only [norm_iteratedFDeriv_zero] using hv
  rcases n with _ | n
  · change ‖iteratedFDeriv ℝ 1 L x‖ ≤ K
    rw [norm_iteratedFDeriv_one, L.fderiv]
    exact hL
  · rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      LinearIsometryEquiv.norm_map]
    rw [show fderiv ℝ (fun x => L x) = (fun _ => L) from funext (fun _ => L.fderiv)]
    rw [iteratedFDeriv_succ_const]
    change ‖(0 : E [×n + 1]→L[ℝ] (E →L[ℝ] F))‖ ≤ K
    exact ContinuousMultilinearMap.opNorm_zero.le.trans hK

theorem iterated_product_coordinates_bound (n : ℕ) (p : ℝ×ℝ) {K : ℝ}
    (hK : 1 ≤ K) (hp : |p.1| ≤ K) (hq : |p.2| ≤ K) :
    ‖iteratedFDeriv ℝ n (fun q : ℝ×ℝ => q.1*q.2) p‖ ≤ 2^n * K^2 := by
  have hk0 : 0 ≤ K := by linarith
  have hfst : ∀ i, ‖iteratedFDeriv ℝ i (fun q : ℝ×ℝ => q.1) p‖ ≤ K := by
    intro i
    exact norm_iteratedFDeriv_linear_le (ContinuousLinearMap.fst ℝ ℝ ℝ) p i hk0 hp
      ((ContinuousLinearMap.norm_fst_le ..).trans hK)
  have hsnd : ∀ i, ‖iteratedFDeriv ℝ i (fun q : ℝ×ℝ => q.2) p‖ ≤ K := by
    intro i
    exact norm_iteratedFDeriv_linear_le (ContinuousLinearMap.snd ℝ ℝ ℝ) p i hk0 hq
      ((ContinuousLinearMap.norm_snd_le ..).trans hK)
  refine (norm_iteratedFDeriv_mul_at_le contDiffAt_fst contDiffAt_snd).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ) * K * K := by
      gcongr with i hi
      · exact hfst i
      · exact hsnd (n-i)
    _ = 2^n * K^2 := by
      simp only [← Finset.sum_mul]
      rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      ring

theorem iterated_product_coordinates_geometric_bound (n : ℕ) (hn : 1 ≤ n)
    (p : ℝ×ℝ) {K : ℝ} (hK : 1 ≤ K) (hp : |p.1| ≤ K) (hq : |p.2| ≤ K) :
    ‖iteratedFDeriv ℝ n (fun q : ℝ×ℝ => q.1*q.2) p‖ ≤ (2*K^2)^n := by
  refine (iterated_product_coordinates_bound n p hK hp hq).trans ?_
  rw [mul_pow]
  gcongr
  exact le_self_pow₀ (by nlinarith : 1 ≤ K^2) (by omega)

end RadialPower

#print axioms RadialPower.norm_iteratedFDeriv_linear_le
#print axioms RadialPower.iterated_product_coordinates_bound
#print axioms RadialPower.iterated_product_coordinates_geometric_bound
