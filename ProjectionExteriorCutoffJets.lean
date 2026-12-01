import ProjectionBoundaryCutoff
import PowerNearCalculus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace RadialPower.ProjectionSpatial

theorem exteriorCutoff_translation (ξ : Plane) (d : ℝ) (hd : 0 < d)
    (x : Plane) :
    exteriorCutoff ξ d hd x =
      exteriorCutoff (0 : Plane) d hd (x - ξ) := by
  simp [exteriorCutoff, ContDiffBump.toFun, centreBump]

theorem exteriorCutoff_translation_fun (ξ : Plane) (d : ℝ)
    (hd : 0 < d) :
    exteriorCutoff ξ d hd =
      fun x => exteriorCutoff (0 : Plane) d hd (x - ξ) := by
  funext x
  exact exteriorCutoff_translation ξ d hd x

theorem exteriorCutoff_contDiff (ξ : Plane) (d : ℝ) (hd : 0 < d)
    (N : ℕ) :
    ContDiff ℝ N (exteriorCutoff ξ d hd) := by
  have hconst : ContDiff ℝ N (fun _ : Plane => (1 : ℝ)) :=
    contDiff_const
  have hbump :
      ContDiff ℝ N (fun x : Plane => centreBump ξ d hd x) :=
    (centreBump ξ d hd).contDiff
  exact hconst.sub hbump

theorem exteriorCutoff_translated_iteratedFDeriv (n : ℕ)
    (ξ x : Plane) (d : ℝ) (hd : 0 < d) :
    iteratedFDeriv ℝ n (exteriorCutoff ξ d hd) x =
      iteratedFDeriv ℝ n (exteriorCutoff (0 : Plane) d hd) (x - ξ) := by
  rw [exteriorCutoff_translation_fun ξ d hd]
  exact iteratedFDeriv_comp_sub n ξ x

/-- A common bound for actual cutoff jets, independent of the centre. -/
theorem exteriorCutoff_jets_uniform (N : ℕ) (d : ℝ)
    (hd : 0 < d) (R : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ ξ x : Plane, ‖x - ξ‖ ≤ R →
        ∀ n : ℕ, n ≤ N →
          ‖iteratedFDeriv ℝ n (exteriorCutoff ξ d hd) x‖ ≤ K := by
  let S : Set Plane := Metric.closedBall (0 : Plane) R
  have hS : IsCompact S := isCompact_closedBall (0 : Plane) R
  have hsmooth :
      ContDiff ℝ N (exteriorCutoff (0 : Plane) d hd) :=
    exteriorCutoff_contDiff (0 : Plane) d hd N
  have hb (j : Fin (N + 1)) :
      ∃ B : ℝ, ∀ x ∈ S,
        ‖iteratedFDeriv ℝ (j : ℕ)
          (exteriorCutoff (0 : Plane) d hd) x‖ ≤ B := by
    apply hS.exists_bound_of_continuousOn
    intro x hx
    exact ((hsmooth.contDiffAt).continuousAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt)).continuousWithinAt
  choose B hB using hb
  let K : ℝ := max 1 (∑ j : Fin (N + 1), |B j|)
  refine ⟨K, le_max_left _ _, ?_⟩
  intro ξ x hxR n hn
  have hx : x - ξ ∈ S := by
    simpa only [S, Metric.mem_closedBall, dist_zero_right] using hxR
  let j : Fin (N + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
  rw [exteriorCutoff_translated_iteratedFDeriv]
  calc
    ‖iteratedFDeriv ℝ n
        (exteriorCutoff (0 : Plane) d hd) (x - ξ)‖
        ≤ B j := hB j (x - ξ) hx
    _ ≤ |B j| := le_abs_self _
    _ ≤ ∑ i : Fin (N + 1), |B i| :=
      Finset.single_le_sum
        (fun i _ => abs_nonneg (B i)) (Finset.mem_univ j)
    _ ≤ K := le_max_right _ _

theorem exterior_product_eventually_zero {ξ x : Plane} {d : ℝ}
    (hd : 0 < d) (f : Plane → ℝ)
    (hx : ‖x - ξ‖ < d / 4) :
    (fun y => exteriorCutoff ξ d hd y * f y) =ᶠ[𝓝 x]
      (fun _ : Plane => (0 : ℝ)) := by
  have hball : x ∈ Metric.ball ξ (centreBump ξ d hd).rIn := by
    change dist x ξ < d / 4
    simpa only [dist_eq_norm] using hx
  have hone := (centreBump ξ d hd).eventuallyEq_one_of_mem_ball hball
  filter_upwards [hone] with y hy
  change centreBump ξ d hd y = 1 at hy
  simp [exteriorCutoff, hy]

theorem exterior_product_iteratedFDeriv_eq_zero {ξ x : Plane}
    {d : ℝ} (hd : 0 < d) (f : Plane → ℝ)
    (hx : ‖x - ξ‖ < d / 4) (n : ℕ) :
    iteratedFDeriv ℝ n
      (fun y => exteriorCutoff ξ d hd y * f y) x = 0 := by
  have heq := exterior_product_eventually_zero hd f hx
  have hjet := (heq.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds
  rw [hjet]
  simp

/-- Quantitative smooth lifting from actual jets on the punctured annulus.
The constant is chosen before the centre, function, and jet bound. -/
theorem exterior_product_finite_jets (N : ℕ) (d : ℝ)
    (hd : 0 < d) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ξ : Plane) (f : Plane → ℝ) (A : ℝ), 0 ≤ A →
        (∀ x : Plane, x ≠ ξ → ContDiffAt ℝ N f x) →
        (∀ x : Plane, d / 4 ≤ ‖x - ξ‖ → ‖x - ξ‖ ≤ R →
          ∀ n : ℕ, n ≤ N → ‖iteratedFDeriv ℝ n f x‖ ≤ A) →
        ContDiff ℝ N (fun x => exteriorCutoff ξ d hd x * f x) ∧
          ∀ x : Plane, ‖x - ξ‖ ≤ R →
            ∀ n : ℕ, n ≤ N →
              ‖iteratedFDeriv ℝ n
                (fun y => exteriorCutoff ξ d hd y * f y) x‖ ≤ C * A := by
  obtain ⟨K, hK, hcutoff⟩ := exteriorCutoff_jets_uniform N d hd R
  let B : ℕ → ℝ := fun n =>
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * K
  let C : ℝ := 1 + ∑ j : Fin (N + 1), |B (j : ℕ)|
  have hsum :
      0 ≤ ∑ j : Fin (N + 1), |B (j : ℕ)| :=
    Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hCpos : 0 < C := by
    dsimp [C]
    linarith
  have hBC (n : ℕ) (hn : n ≤ N) : B n ≤ C := by
    let j : Fin (N + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
    have hsingle :
        |B (j : ℕ)| ≤ ∑ i : Fin (N + 1), |B (i : ℕ)| :=
      Finset.single_le_sum
        (f := fun i : Fin (N + 1) => |B (i : ℕ)|)
        (fun i _ => abs_nonneg (B (i : ℕ))) (Finset.mem_univ j)
    have habs : B n ≤ |B n| := le_abs_self _
    change |B n| ≤ ∑ i : Fin (N + 1), |B (i : ℕ)| at hsingle
    dsimp [C]
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro ξ f A hA hf hjets
  refine ⟨exterior_product_contDiff hd hf, ?_⟩
  intro x hxR n hn
  by_cases hxinner : ‖x - ξ‖ < d / 4
  · rw [exterior_product_iteratedFDeriv_eq_zero hd f hxinner n, norm_zero]
    exact mul_nonneg hCpos.le hA
  · have hxouter : d / 4 ≤ ‖x - ξ‖ := le_of_not_gt hxinner
    have hrad : 0 < ‖x - ξ‖ := by
      have hdquarter : 0 < d / 4 := by positivity
      exact hdquarter.trans_le hxouter
    have hxne : x ≠ ξ := by
      intro heq
      subst x
      simp at hrad
    have hfn : ContDiffAt ℝ n f x :=
      (hf x hxne).of_le (by exact_mod_cast hn)
    have hcn : ContDiffAt ℝ n (exteriorCutoff ξ d hd) x :=
      (exteriorCutoff_contDiff ξ d hd n).contDiffAt
    have hmul :=
      RadialPower.norm_iteratedFDeriv_mul_at_le hcn hfn
    calc
      ‖iteratedFDeriv ℝ n
          (fun y => exteriorCutoff ξ d hd y * f y) x‖
          ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (exteriorCutoff ξ d hd) x‖ *
              ‖iteratedFDeriv ℝ (n - i) f x‖ := hmul
      _ ≤ ∑ i ∈ Finset.range (n + 1),
          ((n.choose i : ℝ) * K) * A := by
        apply Finset.sum_le_sum
        intro i hi
        have hin : i ≤ n :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hiN : i ≤ N := hin.trans hn
        have hniN : n - i ≤ N := (Nat.sub_le n i).trans hn
        have hchoose : 0 ≤ (n.choose i : ℝ) := by positivity
        have hc :
            (n.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (exteriorCutoff ξ d hd) x‖
              ≤ (n.choose i : ℝ) * K :=
          mul_le_mul_of_nonneg_left
            (hcutoff ξ x hxR i hiN) hchoose
        calc
          (n.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (exteriorCutoff ξ d hd) x‖ *
                ‖iteratedFDeriv ℝ (n - i) f x‖
              ≤ ((n.choose i : ℝ) *
                  ‖iteratedFDeriv ℝ i (exteriorCutoff ξ d hd) x‖) * A :=
            mul_le_mul_of_nonneg_left
              (hjets x hxouter hxR (n - i) hniN)
              (mul_nonneg hchoose (norm_nonneg _))
          _ ≤ ((n.choose i : ℝ) * K) * A :=
            mul_le_mul_of_nonneg_right hc hA
      _ = B n * A := by
        simp only [B, Finset.sum_mul]
      _ ≤ C * A := mul_le_mul_of_nonneg_right (hBC n hn) hA

end RadialPower.ProjectionSpatial
