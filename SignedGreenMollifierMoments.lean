import SignedGreenMollifierFamily

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ContDiff

namespace RadialPower.SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem compact_kernel_jet_moment {K : E → ℝ} (hK : ContDiff ℝ ∞ K)
    (hc : HasCompactSupport K) {ε α : ℝ} (hα : 0 ≤ α)
    (hs : tsupport K ⊆ closedBall 0 ε) (n : ℕ) :
    Integrable (fun y => ‖iteratedFDeriv ℝ n K y‖ * ‖y‖^α) volume ∧
      (∫ y : E, ‖iteratedFDeriv ℝ n K y‖ * ‖y‖^α) ≤
        ε^α * (∫ y : E, ‖iteratedFDeriv ℝ n K y‖) := by
  have hD : Continuous (fun y => ‖iteratedFDeriv ℝ n K y‖) :=
    (hK.continuous_iteratedFDeriv (mod_cast le_top)).norm
  have hcD := (hc.iteratedFDeriv (𝕜 := ℝ) n).norm
  have hi : Integrable (fun y : E => ‖iteratedFDeriv ℝ n K y‖ * ‖y‖^α) volume :=
    (hD.mul (continuous_norm.rpow_const (fun _ => Or.inr hα))).integrable_of_hasCompactSupport hcD.mul_right
  refine ⟨hi,?_⟩
  rw [← integral_const_mul]
  apply integral_mono hi ((hD.integrable_of_hasCompactSupport hcD).const_mul _)
  intro y
  by_cases hz : iteratedFDeriv ℝ n K y = 0
  · simp [hz]
  have hy := hs (support_iteratedFDeriv_subset n hz)
  have hn : ‖y‖ ≤ ε := by simpa only [mem_closedBall_zero_iff] using hy
  calc
    ‖iteratedFDeriv ℝ n K y‖ * ‖y‖^α ≤ ‖iteratedFDeriv ℝ n K y‖ * ε^α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hn hα) (norm_nonneg _)
    _ = _ := mul_comm _ _

theorem mollifier_jet_moment (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ α : ℝ, 0 ≤ α →
      Integrable (fun y => ‖iteratedFDeriv ℝ n
        (scaledKernel (unitMollifierBump.normed volume) ε) y‖ * ‖y‖^α) volume ∧
      (∫ y : E, ‖iteratedFDeriv ℝ n
        (scaledKernel (unitMollifierBump.normed volume) ε) y‖ * ‖y‖^α)
        ≤ C * ε^α * ε⁻¹^n := by
  obtain ⟨C,hC,hCb⟩ := mollifier_jet_l1 n
  refine ⟨C,hC,fun ε hε α hα => ?_⟩
  have hs : tsupport (scaledKernel (unitMollifierBump.normed volume) ε) ⊆ closedBall 0 ε := by
    rw [← scaledMollifierBump_normed hε, ContDiffBump.tsupport_normed_eq]
    exact Subset.rfl
  obtain ⟨hi,hb⟩ := compact_kernel_jet_moment
    (scaledKernel_contDiff _ unitMollifierBump.contDiff_normed)
    (scaledKernel_hasCompactSupport _ hε unitMollifierBump.hasCompactSupport_normed) hα hs n
  refine ⟨hi,hb.trans ?_⟩
  calc
    ε^α * (∫ y : E, ‖iteratedFDeriv ℝ n
        (scaledKernel (unitMollifierBump.normed volume) ε) y‖) ≤ ε^α*(C*ε⁻¹^n) :=
      mul_le_mul_of_nonneg_left (hCb ε hε).2 (Real.rpow_nonneg hε.le _)
    _ = _ := by ring

end RadialPower.SignedGreen
