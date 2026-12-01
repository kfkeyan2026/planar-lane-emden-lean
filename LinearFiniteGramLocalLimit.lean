import LinearFiniteGramEntries

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower.LinearInverse

theorem finite_gram_local_error (S R : ℝ) (hS : 0 ≤ S) (hR : 0 ≤ R) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ p q s : ℝ,
      0 < p → 0 < q → 1/p ≤ δ → 1/q ≤ δ → |s| ≤ S →
      ∀ a : PowerSolution p q s, ∀ b : RadialShooting.Solution s,
      ∀ cu cv : ℝ, 0 ≤ cu → 0 ≤ cv → ∀ i j : Fin 2, ∀ x : GramPlane, ‖x‖ ≤ R →
      |finiteTranslationGramEntry a cu cv i j x - translationGramEntryIntegrand b cu cv i j x| ≤
        ((cu+cv)*K*(1/p+1/q)) * Real.exp (equalProfile ‖x‖) := by
  obtain ⟨δ,K,hδ,hK,hsrc⟩ := finite_power_local_source_bound S R hS hR
  refine ⟨δ,K,hδ,hK,?_⟩
  intro p q s hp hq hpd hqd hs a b cu cv hcu hcv i j x hx
  let H := K*(1/p+1/q)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hr : ‖x‖ ∈ Icc 0 R := ⟨norm_nonneg _,hx⟩
  have hu := massAverage_difference_bound a.equation_u.continuous_source
    b.equation_u.continuous_source hR hr (H := H) (fun t ht => ?_)
  · have hv := massAverage_difference_bound a.equation_v.continuous_source
      b.equation_v.continuous_source hR hr (H := H) (fun t ht => ?_)
    · have hc : |cu * (massAverage (fun t => -powerSource p (a.v t)) ‖x‖ -
          massAverage (fun t => -Real.exp (b.v t)) ‖x‖) +
        cv * (massAverage (fun t => -powerSource q (a.u t)) ‖x‖ -
          massAverage (fun t => -Real.exp (b.u t)) ‖x‖)| ≤ (cu+cv)*H := by
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_mul, abs_of_nonneg hcu, abs_of_nonneg hcv]
        nlinarith [mul_le_mul_of_nonneg_left hu hcu, mul_le_mul_of_nonneg_left hv hcv,
          mul_nonneg hcu hH, mul_nonneg hcv hH]
      have he : finiteTranslationGramEntry a cu cv i j x - translationGramEntryIntegrand b cu cv i j x =
          Real.exp (equalProfile ‖x‖) * (x i*x j/(8+‖x‖^2)) *
            (cu * (massAverage (fun t => -powerSource p (a.v t)) ‖x‖ -
              massAverage (fun t => -Real.exp (b.v t)) ‖x‖) +
              cv * (massAverage (fun t => -powerSource q (a.u t)) ‖x‖ -
              massAverage (fun t => -Real.exp (b.u t)) ‖x‖)) := by
        rw [finiteTranslationGramEntry_eq, translationGramEntryIntegrand_eq]
        ring
      rw [he,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ (Real.exp (equalProfile ‖x‖)*1)*((cu+cv)*H) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (coordinate_gram_factor_le_one x i j)
            (Real.exp_pos _).le) hc (abs_nonneg _) (by positivity)
        _ = _ := by dsimp [H]; ring
    · have hh := hsrc p q s hp hq hpd hqd hs a b t ht
      dsimp [H]
      rw [neg_sub_neg, abs_sub_comm]
      exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) hh
  · have hh := hsrc p q s hp hq hpd hqd hs a b t ht
    dsimp [H]
    rw [neg_sub_neg, abs_sub_comm]
    exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) hh

end RadialPower.LinearInverse
