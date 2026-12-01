import SignedGreenMollifierCancellation
import SignedGreenMollifierMoments

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ContDiff

namespace RadialPower.SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem compact_kernel_convolution_higher_bound {K N : E → ℝ}
    (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) (hN : ContDiff ℝ 1 N)
    {ε H α : ℝ} (hH : 0 ≤ H) (hα : 0 ≤ α)
    (hs : tsupport K ⊆ closedBall 0 ε) (n : ℕ) (x : E)
    (hhold : ∀ y ∈ tsupport K,
      ‖fderiv ℝ N (x-y)-fderiv ℝ N x‖ ≤ H*‖y‖^α) :
    ‖iteratedFDeriv ℝ (n+2) (fun z => ∫ y : E, N (z-y)*K y) x‖ ≤
      H * (∫ y : E, ‖iteratedFDeriv ℝ (n+1) K y‖ * ‖y‖^α) := by
  have hI := (compact_kernel_jet_moment hK hc hα hs (n+1)).1
  have hIn : 0 ≤ ∫ y : E, ‖iteratedFDeriv ℝ (n+1) K y‖ * ‖y‖^α :=
    integral_nonneg fun y => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hH hIn)
  intro v
  rw [smooth_kernel_convolution_cancel hK hc hN n x v]
  let C := H * ∏ i : Fin (n+2), ‖v i‖
  have hC : 0 ≤ C := mul_nonneg hH (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hb (y : E) :
      ‖iteratedFDeriv ℝ (n+1) K y (Fin.tail v) *
        ((fderiv ℝ N (x-y)-fderiv ℝ N x) (v 0))‖ ≤
        C * (‖iteratedFDeriv ℝ (n+1) K y‖ * ‖y‖^α) := by
    by_cases hz : iteratedFDeriv ℝ (n+1) K y = 0
    · simp [hz]
    have hy := support_iteratedFDeriv_subset (𝕜 := ℝ) (n+1) hz
    calc
      _ = ‖iteratedFDeriv ℝ (n+1) K y (Fin.tail v)‖ *
        ‖(fderiv ℝ N (x-y)-fderiv ℝ N x) (v 0)‖ := norm_mul _ _
      _ ≤ (‖iteratedFDeriv ℝ (n+1) K y‖ * ∏ i, ‖Fin.tail v i‖) *
        (‖fderiv ℝ N (x-y)-fderiv ℝ N x‖ * ‖v 0‖) :=
          mul_le_mul (ContinuousMultilinearMap.le_opNorm _ _)
            (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      _ ≤ (‖iteratedFDeriv ℝ (n+1) K y‖ * ∏ i, ‖Fin.tail v i‖) *
        ((H*‖y‖^α) * ‖v 0‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hhold y hy) (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      _ = _ := by
        dsimp [C]
        rw [Fin.prod_univ_succ (fun i : Fin (n+2) => ‖v i‖)]
        simp only [Fin.tail]
        ring
  have hle := norm_integral_le_of_norm_le (hI.const_mul C) (ae_of_all _ hb)
  rw [integral_const_mul] at hle
  calc
    _ ≤ C * (∫ y : E, ‖iteratedFDeriv ℝ (n+1) K y‖ * ‖y‖^α) := hle
    _ = _ := by dsimp [C]; ring

theorem mollifier_higher_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : E → ℝ), ContDiff ℝ 1 N →
      ∀ ε H α : ℝ, 0 < ε → 0 ≤ H → 0 ≤ α → ∀ x : E,
      (∀ y ∈ closedBall x ε, ∀ z ∈ closedBall x ε,
        ‖fderiv ℝ N y-fderiv ℝ N z‖ ≤ H*‖y-z‖^α) →
      ‖iteratedFDeriv ℝ (n+2)
        (fun z => ∫ y : E, N (z-y)*scaledKernel (unitMollifierBump.normed volume) ε y) x‖
        ≤ C*H*ε^α*ε⁻¹^(n+1) := by
  obtain ⟨C,hC,hCb⟩ := mollifier_jet_moment (n+1)
  refine ⟨C,hC,fun N hN ε H α hε hH hα x hh => ?_⟩
  have hs : tsupport (scaledKernel (unitMollifierBump.normed volume) ε) ⊆ closedBall 0 ε := by
    rw [← scaledMollifierBump_normed hε, ContDiffBump.tsupport_normed_eq]
    exact Subset.rfl
  have hb := compact_kernel_convolution_higher_bound
    (scaledKernel_contDiff _ unitMollifierBump.contDiff_normed)
    (scaledKernel_hasCompactSupport _ hε unitMollifierBump.hasCompactSupport_normed)
    hN hH hα hs n x ?_
  · refine hb.trans ?_
    calc
      _ ≤ H*(C*ε^α*ε⁻¹^(n+1)) := mul_le_mul_of_nonneg_left (hCb ε hε α hα).2 hH
      _ = _ := by ring
  · intro y hy
    have hyn : ‖y‖ ≤ ε := by simpa only [mem_closedBall_zero_iff] using hs hy
    have hxy : x-y ∈ closedBall x ε := by
      simpa only [mem_closedBall_iff_norm, sub_sub_cancel_left, norm_neg] using hyn
    simpa only [sub_sub_cancel_left, norm_neg] using hh (x-y) hxy x (mem_closedBall_self hε.le)

end RadialPower.SignedGreen
