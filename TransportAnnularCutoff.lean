import ProjectionExteriorCutoffJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace RadialPower.ProjectionSpatial

/-- The cutoff needs regularity only on the exterior of its zero ball. -/
theorem exterior_product_annular_contDiff {ξ : Plane} {d : ℝ} (hd : 0 < d)
    {N : ℕ} {f : Plane → ℝ}
    (hf : ∀ x : Plane, d / 4 ≤ ‖x - ξ‖ → ContDiffAt ℝ N f x) :
    ContDiff ℝ N (fun x => exteriorCutoff ξ d hd x * f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x - ξ‖ < d / 4
  · exact contDiffAt_const.congr_of_eventuallyEq
      (exterior_product_eventually_zero hd f hx)
  · exact (exteriorCutoff_contDiff ξ d hd N).contDiffAt.mul
      (hf x (le_of_not_gt hx))

/-- Quantitative smooth lifting from actual jets on the punctured annulus.
The constant is chosen before the centre, function, and jet bound. -/
theorem exterior_product_annular_jets (N : ℕ) (d : ℝ)
    (hd : 0 < d) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ξ : Plane) (f : Plane → ℝ) (A : ℝ), 0 ≤ A →
        (∀ x : Plane, d / 4 ≤ ‖x - ξ‖ → ContDiffAt ℝ N f x) →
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
  refine ⟨exterior_product_annular_contDiff hd hf, ?_⟩
  intro x hxR n hn
  by_cases hxinner : ‖x - ξ‖ < d / 4
  · rw [exterior_product_iteratedFDeriv_eq_zero hd f hxinner n, norm_zero]
    exact mul_nonneg hCpos.le hA
  · have hxouter : d / 4 ≤ ‖x - ξ‖ := le_of_not_gt hxinner
    have hfn : ContDiffAt ℝ n f x :=
      (hf x hxouter).of_le (by exact_mod_cast hn)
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
