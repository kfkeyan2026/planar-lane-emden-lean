import ReversePohozaevHarmonicDiskSubmean
import ReversePohozaevHarmonicLogRigidity
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

namespace RadialPower.ReversePohozaev

open Complex InnerProductSpace Metric Set MeasureTheory
open scoped Topology

theorem harmonic_logarithmic_upper_of_integrable_weight
    (h : ℂ → ℝ) (hh : HarmonicOnNhd h univ)
    (m : ℝ) (hm : 0 ≤ m)
    (hint : Integrable (fun z : ℂ => Real.exp (h z) / (1 + ‖z‖) ^ m)) :
    ∃ C : ℝ, ∀ x : ℂ, h x ≤ C + m * Real.log (1 + ‖x‖) := by
  let F : ℂ → ℝ := fun y => Real.exp (h y) / (1 + ‖y‖) ^ m
  let I : ℝ := ∫ y : ℂ, F y
  have hF : Integrable F := hint
  have hFnonneg : ∀ y, 0 ≤ F y := by
    intro y
    dsimp [F]
    positivity
  have hI : 0 ≤ I := integral_nonneg hFnonneg
  have hIone : 0 < I + 1 := by linarith

  obtain ⟨H, hHanalytic, hHre⟩ :=
    hh.exists_analyticOnNhd_univ_re_eq
  have hH : Differentiable ℂ H :=
    fun z => (hHanalytic z (mem_univ z)).differentiableAt
  have hcontinuous : Continuous h := by
    have heq : (fun z => (H z).re) = h := by
      funext z
      exact congrFun hHre z
    rw [← heq]
    exact Complex.continuous_re.comp hH.continuous
  have hexpcontinuous : Continuous (fun y => Real.exp (h y)) :=
    Real.continuous_exp.comp hcontinuous

  refine ⟨Real.log ((I + 1) / Real.pi) + m * Real.log 2, ?_⟩
  intro x
  let B : ℝ := (2 * (1 + ‖x‖)) ^ m
  have hbase : 0 < 1 + ‖x‖ := by positivity
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hpoint :
      ∀ y ∈ closedBall x 1, Real.exp (h y) ≤ B * F y := by
    intro y hy
    have hdist : ‖y - x‖ ≤ 1 := mem_closedBall_iff_norm.mp hy
    have hnorm : ‖y‖ ≤ 1 + ‖x‖ := by
      calc
        ‖y‖ = ‖(y - x) + x‖ := by congr 1; abel
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ 1 + ‖x‖ := by linarith
    have hpow : (1 + ‖y‖) ^ m ≤ B := by
      dsimp [B]
      apply Real.rpow_le_rpow (by positivity) _ hm
      linarith [norm_nonneg x]
    have hden : 0 < (1 + ‖y‖) ^ m := by positivity
    calc
      Real.exp (h y) = (1 + ‖y‖) ^ m * F y := by
        dsimp [F]
        field_simp
      _ ≤ B * F y :=
        mul_le_mul_of_nonneg_right hpow (hFnonneg y)

  have hE :
      IntegrableOn (fun y => Real.exp (h y)) (closedBall x 1) :=
    hexpcontinuous.continuousOn.integrableOn_compact
      (isCompact_closedBall x 1)
  have hBF : IntegrableOn (fun y => B * F y) (closedBall x 1) :=
    (hF.integrableOn).const_mul B
  have hlocal :
      (∫ y in closedBall x 1, Real.exp (h y)) ≤
        B * ∫ y in closedBall x 1, F y := by
    rw [← integral_const_mul]
    apply integral_mono_ae hE hBF
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    exact hpoint y hy
  have hwhole : (∫ y in closedBall x 1, F y) ≤ I := by
    rw [← integral_indicator measurableSet_closedBall]
    apply integral_mono (hF.indicator measurableSet_closedBall) hF
    intro y
    by_cases hy : y ∈ closedBall x 1
    · simp only [indicator_of_mem hy]
      exact le_rfl
    · simp only [indicator_of_notMem hy]
      exact hFnonneg y
  have hbound : Real.pi * Real.exp (h x) ≤ B * (I + 1) := by
    calc
      Real.pi * Real.exp (h x) ≤
          ∫ y in closedBall x 1, Real.exp (h y) :=
        harmonic_exp_disk_submean hh x
      _ ≤ B * ∫ y in closedBall x 1, F y := hlocal
      _ ≤ B * I := mul_le_mul_of_nonneg_left hwhole hB.le
      _ ≤ B * (I + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hB.le
  have hexpbound :
      Real.exp (h x) ≤ B * ((I + 1) / Real.pi) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ Real.pi_pos).mpr
    simpa only [mul_comm] using hbound
  have hidentity :
      Real.exp
          (Real.log ((I + 1) / Real.pi) + m * Real.log 2 +
            m * Real.log (1 + ‖x‖)) =
        B * ((I + 1) / Real.pi) := by
    have hquot : 0 < (I + 1) / Real.pi :=
      div_pos hIone Real.pi_pos
    rw [Real.exp_add, Real.exp_add, Real.exp_log hquot]
    rw [mul_comm m (Real.log 2),
      mul_comm m (Real.log (1 + ‖x‖))]
    rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_def_of_pos hbase]
    dsimp [B]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hbase.le]
    ring
  apply Real.exp_le_exp.mp
  rw [hidentity]
  exact hexpbound

theorem harmonic_constant_of_integrable_weight
    (h : ℂ → ℝ) (hh : HarmonicOnNhd h univ)
    (m : ℝ) (hm : 0 ≤ m)
    (hint : Integrable (fun z : ℂ => Real.exp (h z) / (1 + ‖z‖) ^ m)) :
    ∀ z w : ℂ, h z = h w := by
  obtain ⟨C, hupper⟩ :=
    harmonic_logarithmic_upper_of_integrable_weight h hh m hm hint
  exact harmonic_constant_of_logarithmic_upper_growth h hh m C hm hupper

end RadialPower.ReversePohozaev
