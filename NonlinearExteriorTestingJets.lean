import LinearTestingWeightSmooth
import ProjectionExteriorCutoffJets
import Mathlib.Analysis.Calculus.ContDiff.Comp

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace RadialPower.NonlinearFixedPoint

open ProjectedLinear ProjectionSpatial

local notation "E" => EuclideanSpace ℝ (Fin 2)

def exteriorTestingKernel
    (χ : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (j : Fin 2) (δ : ℝ) (y : E) : ℝ :=
  exteriorCutoff (0 : E) r hr y *
    (χ ‖y‖ * (64 * δ ^ 3 * y j / (8 * δ ^ 2 + ‖y‖ ^ 2) ^ 3))

theorem exteriorTestingKernel_uniform_two_jets
    {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1)
    {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ j : Fin 2, ∀ δ : ℝ, δ ∈ Icc (0 : ℝ) 1 →
        ContDiff ℝ 2 (exteriorTestingKernel χ r hr j δ) ∧
          ∀ y : E, ‖y‖ ≤ R →
            ∀ n : ℕ, n ≤ 2 →
              ‖iteratedFDeriv ℝ n
                (exteriorTestingKernel χ r hr j δ) y‖ ≤ C := by
  have hradial : ContDiff ℝ 2 (fun y : E => χ ‖y‖) := by
    simpa using (radial_cutoff_contDiff hχ hnear (0 : E))
  have hcutoff :
      ContDiff ℝ 2 (exteriorCutoff (0 : E) r hr) :=
    exteriorCutoff_contDiff (0 : E) r hr 2
  have hzero :
      exteriorCutoff (0 : E) r hr =ᶠ[𝓝 (0 : E)]
        (fun _ : E => (0 : ℝ)) := by
    have hx : ‖(0 : E) - 0‖ < r / 4 := by
      simpa only [sub_self, norm_zero] using
        (div_pos hr (by norm_num : (0 : ℝ) < 4))
    simpa only [mul_one] using
      (exterior_product_eventually_zero hr
        (fun _ : E => (1 : ℝ)) hx)
  let L : Set (ℝ × E) :=
    Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) R
  have hL : IsCompact L :=
    isCompact_Icc.prod (isCompact_closedBall (0 : E) R)
  have hper :
      ∀ j : Fin 2, ∃ C : ℝ, 0 < C ∧
        ∀ δ : ℝ, δ ∈ Icc (0 : ℝ) 1 →
          ContDiff ℝ 2 (exteriorTestingKernel χ r hr j δ) ∧
            ∀ y : E, ‖y‖ ≤ R →
              ∀ n : ℕ, n ≤ 2 →
                ‖iteratedFDeriv ℝ n
                  (exteriorTestingKernel χ r hr j δ) y‖ ≤ C := by
    intro j
    let F : ℝ × E → ℝ :=
      fun s => exteriorTestingKernel χ r hr j s.1 s.2
    have hF : ContDiff ℝ 2 F := by
      rw [contDiff_iff_contDiffAt]
      rintro ⟨δ, y⟩
      by_cases hy : y = 0
      · subst y
        apply
          (contDiffAt_const :
            ContDiffAt ℝ 2 (fun _ : ℝ × E => (0 : ℝ))
              (δ, (0 : E))).congr_of_eventuallyEq
        have hsnd :
            Tendsto (Prod.snd : ℝ × E → E)
              (𝓝 (δ, (0 : E))) (𝓝 (0 : E)) :=
          continuous_snd.continuousAt
        have hz :
            (fun s : ℝ × E => exteriorCutoff (0 : E) r hr s.2)
              =ᶠ[𝓝 (δ, (0 : E))] (fun _ => (0 : ℝ)) := by
          exact hsnd.eventually
            (show ∀ᶠ y in 𝓝 (0 : E),
              exteriorCutoff (0 : E) r hr y = 0 from hzero)
        filter_upwards [hz] with s hs
        simp [F, exteriorTestingKernel, hs]
      · have hn :
            ContDiffAt ℝ 2 (fun s : ℝ × E => ‖s.2‖) (δ, y) :=
          contDiffAt_snd.norm ℝ hy
        have hnum :
            ContDiffAt ℝ 2
              (fun s : ℝ × E => 64 * s.1 ^ 3 * s.2 j) (δ, y) := by
          fun_prop
        have hden :
            ContDiffAt ℝ 2
              (fun s : ℝ × E =>
                (8 * s.1 ^ 2 + ‖s.2‖ ^ 2) ^ 3) (δ, y) := by
          fun_prop
        have hpositive : 0 < 8 * δ ^ 2 + ‖y‖ ^ 2 := by
          have hp : 0 < ‖y‖ := norm_pos_iff.mpr hy
          nlinarith [sq_nonneg δ]
        have hquot := hnum.div hden
          (pow_ne_zero 3 (ne_of_gt hpositive))
        have hc :
            ContDiffAt ℝ 2
              (fun s : ℝ × E => exteriorCutoff (0 : E) r hr s.2)
              (δ, y) :=
          hcutoff.contDiffAt.comp (δ, y) contDiffAt_snd
        have hrχ :
            ContDiffAt ℝ 2 (fun s : ℝ × E => χ ‖s.2‖) (δ, y) :=
          hradial.contDiffAt.comp (δ, y) contDiffAt_snd
        exact hc.mul (hrχ.mul hquot)
    let D : ℝ × E → E →L[ℝ] ℝ :=
      fun s => fderiv ℝ (exteriorTestingKernel χ r hr j s.1) s.2
    have hFpull :
        ContDiff ℝ 2
          (Function.uncurry
            (fun s : ℝ × E => exteriorTestingKernel χ r hr j s.1)) := by
      change ContDiff ℝ 2
        (fun p : (ℝ × E) × E => F (p.1.1, p.2))
      exact hF.comp (by fun_prop)
    have hD : ContDiff ℝ 1 D :=
      hFpull.fderiv contDiff_snd (by norm_num)
    let DD : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ :=
      fun s =>
        fderiv ℝ
          (fun y : E =>
            fderiv ℝ (exteriorTestingKernel χ r hr j s.1) y) s.2
    have hDpull :
        ContDiff ℝ 1
          (Function.uncurry
            (fun s : ℝ × E =>
              fun y : E =>
                fderiv ℝ (exteriorTestingKernel χ r hr j s.1) y)) := by
      change ContDiff ℝ 1
        (fun p : (ℝ × E) × E => D (p.1.1, p.2))
      exact hD.comp (by fun_prop)
    have hDD : ContDiff ℝ 0 DD :=
      hDpull.fderiv contDiff_snd (by norm_num)
    have hDDcont : Continuous DD := hDD.continuous
    have hnorm :
        Continuous (norm : (E →L[ℝ] E →L[ℝ] ℝ) → ℝ) :=
      @continuous_norm (E →L[ℝ] E →L[ℝ] ℝ) inferInstance
    obtain ⟨C₀, hC₀⟩ :=
      hL.exists_bound_of_continuousOn hF.continuous.continuousOn
    obtain ⟨C₁, hC₁⟩ :=
      hL.exists_bound_of_continuousOn hD.continuous.continuousOn
    obtain ⟨C₂, hC₂⟩ :=
      hL.exists_bound_of_continuousOn
        (f := fun s : ℝ × E => ‖DD s‖)
        (show ContinuousOn (fun s : ℝ × E => (‖DD s‖ : ℝ)) L from
          (hnorm.comp hDDcont).continuousOn)
    refine ⟨|C₀| + |C₁| + |C₂| + 1, ?_, ?_⟩
    · positivity
    · intro δ hδ
      have hk : ContDiff ℝ 2 (exteriorTestingKernel χ r hr j δ) := by
        change ContDiff ℝ 2 (fun y : E => F (δ, y))
        exact hF.comp (by fun_prop)
      refine ⟨hk, ?_⟩
      intro y hy n hn
      have hs : (δ, y) ∈ L := by
        change δ ∈ Icc (0 : ℝ) 1 ∧ y ∈ closedBall (0 : E) R
        exact ⟨hδ, by simpa [Metric.mem_closedBall, dist_eq_norm] using hy⟩
      have hb₀ := hC₀ (δ, y) hs
      have hb₁ := hC₁ (δ, y) hs
      have hb₂ : ‖DD (δ, y)‖ ≤ C₂ :=
        (Real.le_norm_self ‖DD (δ, y)‖).trans (hC₂ (δ, y) hs)
      have ha₀ := le_abs_self C₀
      have ha₁ := le_abs_self C₁
      have ha₂ := le_abs_self C₂
      interval_cases n
      · rw [norm_iteratedFDeriv_zero]
        change ‖F (δ, y)‖ ≤ |C₀| + |C₁| + |C₂| + 1
        linarith [abs_nonneg C₁, abs_nonneg C₂]
      · rw [norm_iteratedFDeriv_one]
        change ‖D (δ, y)‖ ≤ |C₀| + |C₁| + |C₂| + 1
        linarith [abs_nonneg C₀, abs_nonneg C₂]
      · rw [← norm_iteratedFDeriv_fderiv (n := 1),
          norm_iteratedFDeriv_one]
        change ‖DD (δ, y)‖ ≤ |C₀| + |C₁| + |C₂| + 1
        linarith [abs_nonneg C₀, abs_nonneg C₁]
  choose C hCpos hC using hper
  refine ⟨(∑ j : Fin 2, C j) + 1, ?_, ?_⟩
  · have hs : 0 ≤ ∑ j : Fin 2, C j :=
      Finset.sum_nonneg (fun j _ => le_of_lt (hCpos j))
    linarith
  · intro j δ hδ
    obtain ⟨hk, hb⟩ := hC j δ hδ
    refine ⟨hk, ?_⟩
    intro y hy n hn
    have hj : C j ≤ ∑ k : Fin 2, C k :=
      Finset.single_le_sum
        (fun k _ => le_of_lt (hCpos k))
        (Finset.mem_univ j)
    exact (hb y hy n hn).trans (by linarith)

end RadialPower.NonlinearFixedPoint
