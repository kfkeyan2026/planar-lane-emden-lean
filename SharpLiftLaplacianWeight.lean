import SharpPhysicalMomentLift
import SharpCompactLaplacianWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Metric
open scoped ContDiff BigOperators
namespace RadialPower.SharpInverse
open Residual
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem momentLift_laplacian_weight {σ:ℝ} (hσ:0 ≤ σ):
    ∃C:ℝ,0 < C ∧ ∀δ:ℝ,0 < δ→∀ξ x:E,∀j:Fin 2,
      |Laplacian.laplacian (momentLift δ ξ j) x| ≤ C*scaledBubbleWeight σ δ ξ x:=by
  classical
  have hh (j:Fin 2):=compact_laplacian_scaled_weight
    ((momentLift_contDiff 1 (0:E) j).of_le (show (2:ℕ∞ω)≤∞ from WithTop.coe_le_coe.mpr le_top))
    (show tsupport (momentLift 1 (0:E) j)⊆closedBall (0:E) 2 from
      (momentLift_tsupport (by norm_num) (0:E) j).trans
        (closedBall_subset_closedBall (by norm_num))) hσ
  choose C hC hbound using hh
  let B:ℝ:=1+∑j:Fin 2,|C j|
  have hB:0 < B:=by
    have hs:=Finset.sum_nonneg (fun j (_:j∈(Finset.univ:Finset (Fin 2)))=>abs_nonneg (C j))
    dsimp [B]
    linarith
  have hCB (j:Fin 2):C j ≤ B:=by
    have hs:=Finset.single_le_sum (f:=fun j:Fin 2=>|C j|) (fun j _=>abs_nonneg (C j))
      (Finset.mem_univ j)
    dsimp [B]
    linarith [le_abs_self (C j)]
  refine ⟨B,hB,?_⟩
  intro δ hδ ξ x j
  have he:(fun y:E=>momentLift 1 (0:E) j (δ⁻¹ • (y-ξ)))=momentLift δ ξ j:=by
    funext y
    simp only [momentLift,inv_one,sub_zero,one_smul]
  have h:=hbound j δ hδ ξ x
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hCB j) (scaledBubbleWeight_pos σ hδ ξ x).le)

end RadialPower.SharpInverse
