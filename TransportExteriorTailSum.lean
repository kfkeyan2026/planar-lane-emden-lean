import TransportResidualCalculus
import TransportLocalTailSum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open scoped BigOperators

namespace RadialPower.Geometric

theorem exterior_tail_sum_value_deriv_bound {n : ℕ}
    (TU TV RU RV : Fin n → ℝ → ℝ) (t : ℝ) {Cr Ct e : ℝ}
    (hCr : 0 ≤ Cr) (hCt : 0 ≤ Ct) (he : 0 ≤ e)
    (hRU : ∀ j, DifferentiableAt ℝ (RU j) t)
    (hRV : ∀ j, DifferentiableAt ℝ (RV j) t)
    (hTU : ∀ j, DifferentiableAt ℝ (TU j) t)
    (hTV : ∀ j, DifferentiableAt ℝ (TV j) t)
    (hR : ∀ j,
      |RU j t| + |RV j t| + |deriv (RU j) t| + |deriv (RV j) t| ≤ Cr * e)
    (hT : ∀ j,
      |TU j t| + |TV j t| + |deriv (TU j) t| + |deriv (TV j) t| ≤ Ct * e) :
    let U := fun s => ∑ j, (TU j s - RU j s)
    let V := fun s => ∑ j, (TV j s - RV j s)
    HasDerivAt U (deriv U t) t ∧ HasDerivAt V (deriv V t) t ∧
      |U t| + |V t| ≤ (n : ℝ) * (Ct + Cr) * e ∧
      |deriv U t| + |deriv V t| ≤ (n : ℝ) * (Ct + Cr) * e := by
  classical
  dsimp only
  have _hC : 0 ≤ (Ct + Cr) * e :=
    mul_nonneg (add_nonneg hCt hCr) he
  have hdU :
      HasDerivAt (fun s => ∑ j, (TU j s - RU j s))
        (∑ j, (deriv (TU j) t - deriv (RU j) t)) t := by
    have hs := HasDerivAt.sum
      (u := Finset.univ)
      (fun j _hj => (hTU j).hasDerivAt.sub (hRU j).hasDerivAt)
    convert! hs using 1
    funext s
    simp only [Finset.sum_apply, Pi.sub_apply]
  have hdV :
      HasDerivAt (fun s => ∑ j, (TV j s - RV j s))
        (∑ j, (deriv (TV j) t - deriv (RV j) t)) t := by
    have hs := HasDerivAt.sum
      (u := Finset.univ)
      (fun j _hj => (hTV j).hasDerivAt.sub (hRV j).hasDerivAt)
    convert! hs using 1
    funext s
    simp only [Finset.sum_apply, Pi.sub_apply]
  have hValue : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      |TU j t - RU j t| + |TV j t - RV j t| ≤ (Ct + Cr) * e := by
    intro j _hj
    have hsub := add_le_add
      (abs_sub (TU j t) (RU j t))
      (abs_sub (TV j t) (RV j t))
    nlinarith [hT j, hR j,
      abs_nonneg (deriv (TU j) t), abs_nonneg (deriv (TV j) t),
      abs_nonneg (deriv (RU j) t), abs_nonneg (deriv (RV j) t)]
  have hDeriv : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      |deriv (TU j) t - deriv (RU j) t| +
        |deriv (TV j) t - deriv (RV j) t| ≤ (Ct + Cr) * e := by
    intro j _hj
    have hsub := add_le_add
      (abs_sub (deriv (TU j) t) (deriv (RU j) t))
      (abs_sub (deriv (TV j) t) (deriv (RV j) t))
    nlinarith [hT j, hR j,
      abs_nonneg (TU j t), abs_nonneg (TV j t),
      abs_nonneg (RU j t), abs_nonneg (RV j t)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdU.deriv]
    exact hdU
  · rw [hdV.deriv]
    exact hdV
  · simpa only [Finset.card_univ, Fintype.card_fin, mul_assoc] using
      RadialPower.Residual.paired_finite_sum_bound Finset.univ
        (fun j => TU j t - RU j t)
        (fun j => TV j t - RV j t) hValue
  · rw [hdU.deriv, hdV.deriv]
    simpa only [Finset.card_univ, Fintype.card_fin, mul_assoc] using
      RadialPower.Residual.paired_finite_sum_bound Finset.univ
        (fun j => deriv (TU j) t - deriv (RU j) t)
        (fun j => deriv (TV j) t - deriv (RV j) t) hDeriv

end RadialPower.Geometric
