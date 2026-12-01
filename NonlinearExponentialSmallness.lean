import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import ProjectionPhysicalRemainder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter
open scoped Topology
namespace RadialPower.NonlinearFixedPoint
open ProjectionCell

/-- A single threshold controls both the admissible nonlinear radius and
the contraction constant, uniformly over every concentration rate bounded
below by a fixed positive number. -/
theorem uniform_exponential_contraction_threshold {lam0 η M D C₀ : ℝ}
    (hlam0 : 0 < lam0) (hη : 0 < η) (hM : 0 < M) (hD : 0 ≤ D) (hC₀ : 0 < C₀) :
    ∃ P : ℝ, 0 < P ∧ ∀ p lam : ℝ, P ≤ p → lam0 ≤ lam →
      0 < (Real.exp (-(p*lam)))^η ∧
      M*(Real.exp (-(p*lam)))^η ≤ C₀/p ∧
      D*p^2*(Real.exp (-(p*lam)))^η ≤ 1/2 := by
  have hlim₁ : Tendsto (fun p : ℝ => M*p*Real.exp (-(η*lam0)*p)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (η*lam0) (mul_pos hη hlam0)).const_mul M
    simpa only [Real.rpow_one,mul_zero,mul_assoc] using hh
  have hlim₂ : Tendsto (fun p : ℝ => D*p^2*Real.exp (-(η*lam0)*p)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (η*lam0) (mul_pos hη hlam0)).const_mul D
    simpa only [Real.rpow_two,mul_zero,mul_assoc] using hh
  obtain ⟨P₁,hP₁⟩ := eventually_atTop.1 (hlim₁.eventually (gt_mem_nhds hC₀))
  obtain ⟨P₂,hP₂⟩ := eventually_atTop.1
    (hlim₂.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
  refine ⟨max 1 (max P₁ P₂),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro p lam hp hlam
  have hp1 : 1 ≤ p := (le_max_left _ _).trans hp
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hp₁ : P₁ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hp₂ : P₂ ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
  have he : (Real.exp (-(p*lam)))^η = Real.exp (-(η*lam)*p) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    congr 1
    ring
  have heBound : (Real.exp (-(p*lam)))^η ≤ Real.exp (-(η*lam0)*p) := by
    rw [he]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hlam (mul_nonneg hη.le hp0.le)
    nlinarith
  refine ⟨Real.rpow_pos_of_pos (Real.exp_pos _) _,?_,?_⟩
  · apply (le_div_iff₀ hp0).mpr
    calc
      _ = (M*p)*(Real.exp (-(p*lam)))^η := by ring
      _ ≤ (M*p)*Real.exp (-(η*lam0)*p) := mul_le_mul_of_nonneg_left heBound (mul_nonneg hM.le hp0.le)
      _ ≤ C₀ := (hP₁ p hp₁).le
  · exact (mul_le_mul_of_nonneg_left heBound (mul_nonneg hD (sq_nonneg p))).trans (hP₂ p hp₂).le

/-- The literal manuscript concentration rate has a common positive lower
bound on the original closed ratio interval, so the threshold is uniform in kappa. -/
theorem actual_concentration_contraction_threshold {k₀ k₁ η M D C₀ : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hη : 0 < η)
    (hM : 0 < M) (hD : 0 ≤ D) (hC₀ : 0 < C₀) :
    ∃ P : ℝ, 0 < P ∧ ∀ p κ : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
      0 < (Real.exp (-(p*concentrationRate κ)))^η ∧
      M*(Real.exp (-(p*concentrationRate κ)))^η ≤ C₀/p ∧
      D*p^2*(Real.exp (-(p*concentrationRate κ)))^η ≤ 1/2 := by
  have hk₁ : 0 < k₁ := hk₀.trans_le hk
  obtain ⟨P,hP,hh⟩ := uniform_exponential_contraction_threshold
    (show 0 < k₀/(2*(1+k₁)) by positivity) hη hM hD hC₀
  refine ⟨P,hP,?_⟩
  intro p κ hp hκ
  exact hh p (concentrationRate κ) hp (concentrationRate_compact_bounds hk₀ hκ).2.1

end RadialPower.NonlinearFixedPoint
