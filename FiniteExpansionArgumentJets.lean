import FiniteExpansionProfileJets
import PowerParameterComplete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem parameterPower_argument_iteratedDeriv (n : ℕ) {ρ z : ℝ}
    (hρ : 0 < ρ) (hn : (n:ℝ)*ρ < 1) :
    iteratedDeriv n (parameterPower ρ) z=
      iteratedFDerivWithin ℝ n (fun q : ℝ×ℝ => parameterPower q.1 q.2)
        {q | 0 ≤ q.1} (ρ,z) (fun _ => (0,1)) := by
  let L : ℝ →L[ℝ] ℝ×ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
  let F : ℝ×ℝ → ℝ := fun q => (fun p : ℝ×ℝ => parameterPower p.1 p.2) (q+(ρ,0))
  have hbase : L z+(ρ,0)=(ρ,z) := by simp [L]
  have hc : ContDiffAt ℝ n F (L z) := by
    have hp := parameterPower_contDiffAt_positive n (x := (ρ,z)) hρ
      ((lt_div_iff₀ hρ).mpr hn)
    have hp' : ContDiffAt ℝ n (fun p : ℝ×ℝ => parameterPower p.1 p.2) (L z+(ρ,0)) := by
      rw [hbase]
      exact hp
    have hh := hp'.comp (f := fun q : ℝ×ℝ => q+(ρ,0)) (L z)
      (contDiffAt_id.add contDiffAt_const)
    exact hh
  have hh := iteratedFDeriv_comp_linear_local n L hc
  have he : F ∘ L=parameterPower ρ := by funext t; simp [F,L]
  rw [he] at hh
  dsimp only [F] at hh
  have hshift := iteratedFDeriv_comp_add_right (𝕜 := ℝ)
    (f := fun q : ℝ×ℝ => parameterPower q.1 q.2) n (ρ,0) (L z)
  rw [hshift] at hh
  rw [hbase] at hh
  rw [iteratedDeriv_eq_iteratedFDeriv,hh]
  change iteratedFDeriv ℝ n (fun q : ℝ×ℝ => parameterPower q.1 q.2)
      (ρ,z) (fun _ => (0,1))=_
  rw [iteratedFDerivWithin_eq_iteratedFDeriv parameter_halfplane_uniqueDiff
    (parameterPower_contDiffAt_positive n (x := (ρ,z)) hρ ((lt_div_iff₀ hρ).mpr hn)) hρ.le]

theorem parameterPower_argument_iteratedDeriv_norm (n : ℕ) {ρ z : ℝ}
    (hρ : 0 < ρ) (hn : (n:ℝ)*ρ < 1) :
    |iteratedDeriv n (parameterPower ρ) z| ≤
      ‖iteratedFDerivWithin ℝ n (fun q : ℝ×ℝ => parameterPower q.1 q.2)
        {q | 0 ≤ q.1} (ρ,z)‖ := by
  rw [parameterPower_argument_iteratedDeriv n hρ hn,←Real.norm_eq_abs]
  apply ContinuousMultilinearMap.unit_le_opNorm
  exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr (fun _ => by simp)

theorem parameterPower_argument_full_uniform_bound (N : ℕ) (C₀ ζ : ℝ)
    (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 0 < C ∧ (N:ℝ)*ρ₀ < 1 ∧
      ∀ n ≤ N, ∀ ρ z : ℝ, 0 < ρ → ρ ≤ ρ₀ → z ≤ C₀ →
      |iteratedDeriv n (parameterPower ρ) z| ≤
        C*(1+|z|^(parameterPowerPolynomialOrder N))*Real.exp ((1-ζ)*z) := by
  obtain ⟨ρ₀,C,hρ₀,hC,hN,hb⟩ := parameterPower_full_uniform_bound N C₀ ζ hζ hζ1
  refine ⟨ρ₀,C,hρ₀,hC,hN,?_⟩
  intro n hn ρ z hρ hρ₀' hz
  have hnρ : (n:ℝ)*ρ < 1 := (mul_le_mul (by exact_mod_cast hn) hρ₀'
    hρ.le (Nat.cast_nonneg N)).trans_lt hN
  exact (parameterPower_argument_iteratedDeriv_norm n hρ hnρ).trans (hb n hn ρ z hρ.le hρ₀' hz)

end RadialPower

#print axioms RadialPower.parameterPower_argument_iteratedDeriv
#print axioms RadialPower.parameterPower_argument_full_uniform_bound
