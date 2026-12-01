import ProjectionCompactClassicalNorm
import Mathlib.Analysis.Calculus.ContDiff.Bounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set MeasureTheory
open scoped Topology ENNReal BigOperators
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem contDiff_compact_jets_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (N : ℕ) {f : E → F} (hf : ContDiff ℝ N f) {K : Set E} (hK : IsCompact K) :
    ∃ A : ℝ,1 ≤ A ∧ ∀ x ∈ K,∀ n : ℕ,n ≤ N → ‖iteratedFDeriv ℝ n f x‖ ≤ A := by
  have hb (j : Fin (N+1)) : ∃ C : ℝ,∀ x ∈ K,‖iteratedFDeriv ℝ (j : ℕ) f x‖ ≤ C := by
    apply hK.exists_bound_of_continuousOn
    exact (hf.continuous_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt)).continuousOn
  choose C hC using hb
  let A : ℝ := max 1 (∑ j : Fin (N+1),|C j|)
  refine ⟨A,le_max_left _ _,?_⟩
  intro x hx n hn
  let j : Fin (N+1) := ⟨n,Nat.lt_succ_of_le hn⟩
  exact (hC j x hx).trans ((le_abs_self _).trans
    ((Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ j)).trans (le_max_right _ _)))

/-- A fixed C2 cutoff and fixed C2 change of variables preserve a small
genuine two-jet bound on the image of a fixed compact set. -/
theorem compact_cutoff_pullback_two_jet_bound {K : Set E} (hK : IsCompact K)
    {η : E → ℝ} (hη : ContDiff ℝ 2 η) {Φ : E → E} (hΦ : ContDiff ℝ 2 Φ) :
    ∃ C : ℝ,0 < C ∧ ∀ (f : E → ℝ),ContDiff ℝ 2 f → ∀ M : ℝ,0 ≤ M →
      (∀ y ∈ Φ '' K,∀ n : ℕ,n ≤ 2 → ‖iteratedFDeriv ℝ n f y‖ ≤ M) →
      ∀ x ∈ K,∀ n : ℕ,n ≤ 2 →
        ‖iteratedFDeriv ℝ n (fun z => η z*f (Φ z)) x‖ ≤ C*M := by
  obtain ⟨D,hD,hDb⟩ := contDiff_compact_jets_bound 2 hΦ hK
  obtain ⟨A,hA,hAb⟩ := contDiff_compact_jets_bound 2 hη hK
  let B := 2*D^2
  have hDp : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hAp : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hBp : 0 < B := by dsimp [B]; positivity
  refine ⟨4*A*B,by positivity,?_⟩
  intro f hf M hM hb x hx n hn
  have hcomp (k : ℕ) (hk : k ≤ 2) : ‖iteratedFDeriv ℝ k (f ∘ Φ) x‖ ≤ B*M := by
    have hc := norm_iteratedFDeriv_comp_le hf hΦ (by exact_mod_cast hk) x
      (fun i hi => hb (Φ x) ⟨x,hx,rfl⟩ i (hi.trans hk))
      (D := D) (fun i hi hik => (hDb x hx i (hik.trans hk)).trans
        (le_self_pow₀ hD (by omega)))
    have hfac : (k.factorial : ℝ) ≤ 2 := by
      exact_mod_cast (Nat.factorial_le hk : k.factorial ≤ Nat.factorial 2)
    calc
      _ ≤ (k.factorial : ℝ)*M*D^k := hc
      _ ≤ 2*M*D^2 := mul_le_mul (mul_le_mul_of_nonneg_right hfac hM)
        (pow_le_pow_right₀ hD hk) (pow_nonneg hDp.le _) (by positivity)
      _ = B*M := by dsimp [B]; ring
  have hm := norm_iteratedFDeriv_mul_le hη (hf.comp hΦ) x (by exact_mod_cast hn)
  apply hm.trans
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1),(n.choose i : ℝ)*A*(B*M) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hi
      apply mul_le_mul
        (mul_le_mul_of_nonneg_left (hAb x hx i (hin.trans hn)) (by positivity))
        (hcomp (n-i) (Nat.sub_le n i |>.trans hn)) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ)^n*A*(B*M) := by
      rw [← Finset.sum_mul,← Finset.sum_mul]
      have hs : (∑ i ∈ Finset.range (n+1),(n.choose i : ℝ)) = (2 : ℝ)^n := by
        exact_mod_cast Nat.sum_range_choose n
      rw [hs]
    _ ≤ 4*A*(B*M) := by
      have hp : (2 : ℝ)^n ≤ 4 := by
        calc
          (2 : ℝ)^n ≤ (2 : ℝ)^2 := pow_le_pow_right₀ (by norm_num) hn
          _ = 4 := by norm_num
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hAp.le) (by positivity)
    _ = (4*A*B)*M := by ring

end RadialPower.ProjectionBoundaryRegularity
