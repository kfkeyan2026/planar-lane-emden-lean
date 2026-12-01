import Mathlib
import LinearHarmonicUniformLimit

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff

namespace RadialPower.ProjectedLinear

private theorem jet_kernel_norm_le_seven {R : ℝ} (hR : 0 < R)
    {w ζ : ℂ} (hw : ‖w‖ ≤ 3 * R / 4)
    (hζ : ζ ∈ sphere (0 : ℂ) R) :
    ‖herglotzRieszKernel 0 w ζ‖ ≤ 7 := by
  have hζR : ‖ζ‖ = R := by
    simpa only [mem_sphere, dist_zero_right] using hζ
  have hlow : R - ‖w‖ ≤ ‖ζ - w‖ := by
    simpa only [hζR] using norm_sub_norm_le ζ w
  have hden : 0 < ‖ζ - w‖ := by
    linarith
  have hsum : ‖ζ + w‖ ≤ R + ‖w‖ := by
    simpa only [hζR] using norm_add_le ζ w
  have hnum : ‖ζ + w‖ ≤ 7 * ‖ζ - w‖ := by
    linarith
  simp only [herglotzRieszKernel_def, sub_zero, norm_div]
  exact (div_le_iff₀ hden).2 hnum

private theorem jet_real_part_norm_le {G : ℂ → ℂ} {s : Set ℂ}
    (hs : IsOpen s) (hG : AnalyticOnNhd ℂ G s)
    {z : ℂ} (hz : z ∈ s) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (Complex.reCLM ∘ G) z‖ ≤
      ‖iteratedFDeriv ℂ n G z‖ := by
  have hc : ContDiffOn ℂ (n : ℕ∞ω) G s :=
    hG.contDiffOn hs.uniqueDiffOn
  have ht := (hc.ftaylorSeriesWithin hs.uniqueDiffOn).restrictScalars ℝ
  have he := ht.eq_iteratedFDerivWithin_of_uniqueDiffOn
    (m := n) le_rfl hs.uniqueDiffOn hz
  change
    (iteratedFDerivWithin ℂ n G s z).restrictScalars ℝ =
      iteratedFDerivWithin ℝ n G s z at he
  rw [iteratedFDerivWithin_of_isOpen (𝕜 := ℂ) n hs hz,
    iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) n hs hz] at he
  have hGr : AnalyticAt ℝ G z := (hG z hz).restrictScalars
  have hcr : ContDiffAt ℝ (n : ℕ∞ω) G z := hGr.contDiffAt
  rw [Complex.reCLM.iteratedFDeriv_comp_left hcr le_rfl, ← he]
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro v
  change |((iteratedFDeriv ℂ n G z) v).re| ≤
    ‖iteratedFDeriv ℂ n G z‖ * ∏ i, ‖v i‖
  exact (Complex.abs_re_le_norm _).trans
    ((iteratedFDeriv ℂ n G z).le_opNorm v)

theorem harmonic_uniform_two_jet_bound {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : ℂ → ℝ) (M : ℝ), 0 ≤ M →
        HarmonicOnNhd f (Metric.closedBall 0 R) →
        (∀ z ∈ Metric.closedBall (0 : ℂ) R, |f z| ≤ M) →
        ∀ z ∈ Metric.closedBall (0 : ℂ) (R / 2),
          ContDiffAt ℝ 2 f z ∧
            ∀ n : ℕ, n ≤ 2 →
              ‖iteratedFDeriv ℝ n f z‖ ≤ C * M := by
  let r : ℝ := R / 8
  have hr : 0 < r := by
    dsimp [r]
    positivity
  let C : ℝ := 7 + 7 / r + 14 / r ^ 2
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have ha : 0 ≤ 7 / r := by positivity
  have hb : 0 ≤ 14 / r ^ 2 := by positivity
  have hcoeff (n : ℕ) (hn : n ≤ 2) :
      (n.factorial : ℝ) * 7 / r ^ n ≤ C := by
    interval_cases n <;> norm_num [C, Nat.factorial] <;> linarith
  refine ⟨C, hC, ?_⟩
  intro f M hM hf hfbound
  have hfC : ContinuousOn f (closedBall (0 : ℂ) R) := by
    intro ζ hζ
    exact (hf ζ hζ).1.continuousAt.continuousWithinAt
  have hfS : ContinuousOn f (sphere (0 : ℂ) |R|) := by
    apply hfC.mono
    rw [abs_of_pos hR]
    exact sphere_subset_closedBall
  have hcfS : ContinuousOn (fun ζ ↦ (f ζ : ℂ))
      (sphere (0 : ℂ) |R|) :=
    Complex.continuous_ofReal.comp_continuousOn hfS
  have hfi : CircleIntegrable f 0 R := hfS.circleIntegrable'
  have hci : CircleIntegrable (fun ζ ↦ (f ζ : ℂ)) 0 R :=
    hcfS.circleIntegrable'
  have hnot (w : ℂ) (hw : w ∈ ball (0 : ℂ) R) :
      w ∉ sphere (0 : ℂ) |R| := by
    intro hs
    have hwR : ‖w‖ < R := by
      simpa only [mem_ball, dist_zero_right] using hw
    have hsR : ‖w‖ = R := by
      simpa only [mem_sphere, dist_zero_right, abs_of_pos hR] using hs
    linarith
  let G : ℂ → ℂ := fun w ↦
    Real.circleAverage
      (fun ζ ↦ herglotzRieszKernel 0 w ζ • (f ζ : ℂ)) 0 R
  have hG : AnalyticOnNhd ℂ G (ball (0 : ℂ) R) := by
    exact analyticOnNhd_circleAverage_herglotzRieszKernel_smul hci
  have hrepr (w : ℂ) (hw : w ∈ ball (0 : ℂ) R) :
      (G w).re = f w := by
    dsimp only [G]
    exact
      (re_circleAverage_herglotzRieszKernel_smul hfi hw).trans
        (hf.circleAverage_re_herglotzRieszKernel_smul hw)
  have hGbound (w : ℂ) (hw : ‖w‖ ≤ 3 * R / 4) :
      ‖G w‖ ≤ 7 * M := by
    have hwball : w ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right]
      linarith
    have hk : ContinuousOn (herglotzRieszKernel 0 w)
        (sphere (0 : ℂ) |R|) := by
      exact continuousOn_herglotzRieszKernel_sphere hwball
    have hprod : ContinuousOn
        (fun ζ ↦ herglotzRieszKernel 0 w ζ • (f ζ : ℂ))
        (sphere (0 : ℂ) |R|) := hk.smul hcfS
    have hnormint : CircleIntegrable
        (fun ζ ↦ ‖herglotzRieszKernel 0 w ζ • (f ζ : ℂ)‖) 0 R :=
      hprod.norm.circleIntegrable'
    calc
      ‖G w‖ ≤ Real.circleAverage
          (fun ζ ↦ ‖herglotzRieszKernel 0 w ζ • (f ζ : ℂ)‖) 0 R := by
        dsimp only [G]
        simp only [Real.circleAverage_def, norm_smul, Real.norm_eq_abs,
          smul_eq_mul]
        rw [abs_of_nonneg (by positivity)]
        apply mul_le_mul_of_nonneg_left
        · exact intervalIntegral.norm_integral_le_integral_norm
            (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        · positivity
      _ ≤ 7 * M := by
        apply Real.circleAverage_mono_on_of_le_circle hnormint
        intro ζ hζ
        have hζR : ζ ∈ sphere (0 : ℂ) R := by
          simpa only [abs_of_pos hR] using hζ
        calc
          ‖herglotzRieszKernel 0 w ζ • (f ζ : ℂ)‖ =
              ‖herglotzRieszKernel 0 w ζ‖ * |f ζ| := by
            simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 7 * M :=
            mul_le_mul (jet_kernel_norm_le_seven hR hw hζR)
              (hfbound ζ (sphere_subset_closedBall hζR))
              (abs_nonneg _) (by norm_num)
  intro z hz
  have hzR : ‖z‖ ≤ R / 2 := by
    simpa only [mem_closedBall, dist_zero_right] using hz
  have hzball : z ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right]
    linarith
  have hevent : f =ᶠ[𝓝 z] (Complex.reCLM ∘ G) := by
    filter_upwards [isOpen_ball.mem_nhds hzball] with w hw
    exact (hrepr w hw).symm
  have hGr : AnalyticAt ℝ G z := (hG z hzball).restrictScalars
  have hGreal : ContDiffAt ℝ 2 (Complex.reCLM ∘ G) z :=
    hGr.contDiffAt.continuousLinearMap_comp Complex.reCLM
  refine ⟨hGreal.congr_of_eventuallyEq hevent, ?_⟩
  have hsmall (w : ℂ) (hw : w ∈ closedBall z r) :
      ‖w‖ ≤ 3 * R / 4 := by
    have hdist : ‖w - z‖ ≤ r := by
      simpa only [mem_closedBall, dist_eq_norm] using hw
    have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w - z) z
    dsimp only [r] at hdist
    linarith
  have hinside (w : ℂ) (hw : w ∈ closedBall z r) :
      w ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right]
    have hwsmall := hsmall w hw
    linarith
  have hdc : DiffContOnCl ℂ G (ball z r) := by
    constructor
    · intro w hw
      exact (hG w (hinside w (ball_subset_closedBall hw))).differentiableWithinAt
    · intro w hw
      exact ((hG w (hinside w (closure_ball_subset_closedBall hw))).continuousAt).continuousWithinAt
  have hsbound (w : ℂ) (hw : w ∈ sphere z r) :
      ‖G w‖ ≤ 7 * M :=
    hGbound w (hsmall w (sphere_subset_closedBall hw))
  intro n hn
  have hjet :
      ‖iteratedDeriv n G z‖ ≤ (n.factorial : ℝ) * (7 * M) / r ^ n :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      n hr hdc hsbound
  calc
    ‖iteratedFDeriv ℝ n f z‖ =
        ‖iteratedFDeriv ℝ n (Complex.reCLM ∘ G) z‖ := by
      rw [(hevent.iteratedFDeriv ℝ n).eq_of_nhds]
    _ ≤ ‖iteratedFDeriv ℂ n G z‖ :=
      jet_real_part_norm_le isOpen_ball hG hzball n
    _ = ‖iteratedDeriv n G z‖ :=
      norm_iteratedFDeriv_eq_norm_iteratedDeriv
    _ ≤ (n.factorial : ℝ) * (7 * M) / r ^ n := hjet
    _ = ((n.factorial : ℝ) * 7 / r ^ n) * M := by ring
    _ ≤ C * M :=
      mul_le_mul_of_nonneg_right (hcoeff n hn) hM

end RadialPower.ProjectedLinear
