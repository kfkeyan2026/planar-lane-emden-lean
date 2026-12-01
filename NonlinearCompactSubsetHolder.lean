import ProjectionClassicalCompactHolder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section

open Set Metric
open scoped BigOperators

namespace RadialPower.NonlinearFixedPoint

theorem compact_subset_local_holder_bound
    {X : Type*} [PseudoMetricSpace X] {ι : Type*} [Fintype ι]
    {K : Set X} (hK : IsCompact K) (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : K ⊆ ⋃ i, U i) (A : ι → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Set X}, S ⊆ K →
      ∀ {E : Type*} [NormedAddCommGroup E] (F : X → E) (M : ℝ), 0 ≤ M →
      (∀ i, ∀ x ∈ S ∩ U i, ‖F x‖ ≤ A i * M) →
      (∀ i, ∀ x ∈ S ∩ U i, ∀ y ∈ S ∩ U i,
        ‖F x - F y‖ ≤ A i * M * dist x y ^ α) →
      (∀ x ∈ S, ‖F x‖ ≤ C * M) ∧
      ∀ x ∈ S, ∀ y ∈ S, ‖F x - F y‖ ≤ C * M * dist x y ^ α := by
  classical
  obtain ⟨δ, hδ, hLeb⟩ := lebesgue_number_lemma_of_metric hK hU hcover
  let L : ℝ := 1 + ∑ i : ι, |A i|
  have hsum : 0 ≤ ∑ i : ι, |A i| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hL : 0 < L := by
    dsimp [L]
    linarith
  have hAL (i : ι) : A i ≤ L := by
    have hh := Finset.single_le_sum (f := fun i : ι => |A i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp [L]
    linarith [le_abs_self (A i)]
  have hdα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ _
  let C : ℝ := L + 2 * L / (δ ^ α)
  have hCL : L ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_right (by positivity)
  have hC : 0 < C := hL.trans_le hCL
  have hCδ : 2 * L ≤ C * (δ ^ α) := by
    dsimp [C]
    rw [add_mul, div_mul_cancel₀ _ hdα.ne']
    nlinarith [mul_nonneg hL.le hdα.le]
  refine ⟨C, hC, ?_⟩
  intro S hsub E _ F M hM hs hh
  have hsup (x : X) (hx : x ∈ S) : ‖F x‖ ≤ L * M := by
    obtain ⟨i, hi⟩ := hLeb x (hsub hx)
    exact (hs i x ⟨hx, hi (mem_ball_self hδ)⟩).trans
      (mul_le_mul_of_nonneg_right (hAL i) hM)
  refine ⟨fun x hx =>
    (hsup x hx).trans (mul_le_mul_of_nonneg_right hCL hM), ?_⟩
  intro x hx y hy
  have hp : 0 ≤ dist x y ^ α := Real.rpow_nonneg dist_nonneg _
  by_cases hnear : dist x y < δ
  · obtain ⟨i, hi⟩ := hLeb x (hsub hx)
    have hyU : y ∈ U i :=
      hi (by simpa only [mem_ball, dist_comm] using hnear)
    exact (hh i x ⟨hx, hi (mem_ball_self hδ)⟩ y ⟨hy, hyU⟩).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((hAL i).trans hCL) hM) hp)
  · have hfar : δ ≤ dist x y := le_of_not_gt hnear
    have hpow : δ ^ α ≤ dist x y ^ α :=
      Real.rpow_le_rpow hδ.le hfar hα
    calc
      ‖F x - F y‖ ≤ ‖F x‖ + ‖F y‖ := norm_sub_le _ _
      _ ≤ L * M + L * M := add_le_add (hsup x hx) (hsup y hy)
      _ = (2 * L) * M := by ring
      _ ≤ (C * (δ ^ α)) * M := mul_le_mul_of_nonneg_right hCδ hM
      _ ≤ (C * (dist x y ^ α)) * M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow hC.le) hM
      _ = C * M * dist x y ^ α := by ring

end RadialPower.NonlinearFixedPoint
