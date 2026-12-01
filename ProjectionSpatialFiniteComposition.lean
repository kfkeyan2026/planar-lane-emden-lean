import ProjectionNormJets
import PowerNearCalculus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionSpatial

/-- Uniform conversion through every fixed finite order N from actual weighted scalar jets to actual spatial
jets on translated compact annuli. The constant is chosen before the
scalar function, its amplitude, and the centre. -/
theorem radial_composition_finite_jets {d R m : ℝ} (hd : 0 < d) (hm : 2 < m) (N : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (f : ℝ → ℝ) (A : ℝ), 0 ≤ A →
      (∀ r : ℝ, d ≤ r → r ≤ R → ContDiffAt ℝ N f r ∧
        ∀ n ≤ N, |iteratedDeriv n f r| ≤ A*r^(2-m-(n:ℝ))) →
      ∀ ξ x : Plane, d ≤ ‖x-ξ‖ → ‖x-ξ‖ ≤ R →
        ContDiffAt ℝ N (fun y : Plane => f ‖y-ξ‖) x ∧
        ∀ n ≤ N, ‖iteratedFDeriv ℝ n (fun y : Plane => f ‖y-ξ‖) x‖ ≤ B*A := by
  obtain ⟨K,hK,hinner⟩ := translated_norm_jets_uniform_on_annulus (R := R) N hd
  let S : ℝ := max 1 (∑ i : Fin (N+1), d^(2-m-(i:ℕ)))
  have hS : 1 ≤ S := le_max_left _ _
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hweight (r : ℝ) (hr : d ≤ r) (n : ℕ) (hn : n ≤ N) :
      r^(2-m-(n:ℝ)) ≤ S := by
    have hp : r^(2-m-(n:ℝ)) ≤ d^(2-m-(n:ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hd hr (by
        have hn0 : (0:ℝ) ≤ n := by positivity
        linarith)
    let j : Fin (N+1) := ⟨n,by omega⟩
    have hs : d^(2-m-(n:ℝ)) ≤ ∑ i : Fin (N+1), d^(2-m-(i:ℕ)) := by
      exact Finset.single_le_sum (f := fun i : Fin (N+1) => d^(2-m-(i:ℕ)))
        (fun i _ => Real.rpow_nonneg hd.le _) (Finset.mem_univ j)
    exact hp.trans (hs.trans (le_max_right _ _))
  refine ⟨(N.factorial:ℝ)*S*K^N,by positivity,?_⟩
  intro f A hA hf ξ x hdx hxR
  obtain ⟨hg,hgj⟩ := hinner ξ x hdx hxR
  obtain ⟨hc,hcj⟩ := hf ‖x-ξ‖ hdx hxR
  refine ⟨hc.comp x hg,?_⟩
  intro n hn
  have ho (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i f ‖x-ξ‖‖ ≤ A*S := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    exact (hcj i (hi.trans hn)).trans
      (mul_le_mul_of_nonneg_left (hweight _ hdx i (hi.trans hn)) hA)
  have hi (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDeriv ℝ i (fun y : Plane => ‖y-ξ‖) x‖ ≤ K^i := by
    exact (hgj i (hin.trans hn)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hK hi1)
  have hb := norm_iteratedFDeriv_comp_at_le
    (hg.of_le (by exact_mod_cast hn)) (hc.of_le (by exact_mod_cast hn)) ho hi
  have hnfac : (n.factorial:ℝ) ≤ (N.factorial:ℝ) := by
    exact_mod_cast Nat.factorial_le hn
  have hp : K^n ≤ K^N := pow_le_pow_right₀ hK hn
  calc
    _ ≤ (n.factorial:ℝ)*(A*S)*K^n := hb
    _ ≤ (N.factorial:ℝ)*(A*S)*K^N := mul_le_mul
      (mul_le_mul_of_nonneg_right hnfac (mul_nonneg hA hS0.le)) hp
      (pow_nonneg hK0.le n) (by positivity)
    _ = ((N.factorial:ℝ)*S*K^N)*A := by ring

end RadialPower.ProjectionSpatial

#print axioms RadialPower.ProjectionSpatial.radial_composition_finite_jets
