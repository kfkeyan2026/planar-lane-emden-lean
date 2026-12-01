import GeometricFiniteSum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section
open scoped BigOperators

namespace RadialPower.Geometric

theorem local_tail_remainder_hasDerivAt {n : ℕ} (i : Fin n)
    (TU TV RU RV : Fin n → ℝ → ℝ)
    (dTU dTV dRU dRV : Fin n → ℝ) (t : ℝ)
    (hRU : ∀ j, HasDerivAt (RU j) (dRU j) t)
    (hRV : ∀ j, HasDerivAt (RV j) (dRV j) t)
    (hTU : ∀ j ∈ Finset.univ.erase i, HasDerivAt (TU j) (dTU j) t)
    (hTV : ∀ j ∈ Finset.univ.erase i, HasDerivAt (TV j) (dTV j) t) :
    HasDerivAt
      (fun s => -RU i s + ∑ j ∈ Finset.univ.erase i, (TU j s - RU j s))
      (-dRU i + ∑ j ∈ Finset.univ.erase i, (dTU j - dRU j)) t ∧
    HasDerivAt
      (fun s => -RV i s + ∑ j ∈ Finset.univ.erase i, (TV j s - RV j s))
      (-dRV i + ∑ j ∈ Finset.univ.erase i, (dTV j - dRV j)) t := by
  constructor
  · have hs := HasDerivAt.sum
      (fun j hj => (hTU j hj).sub (hRU j))
    convert! ((hRU i).neg.add hs) using 1
    funext s
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  · have hs := HasDerivAt.sum
      (fun j hj => (hTV j hj).sub (hRV j))
    convert! ((hRV i).neg.add hs) using 1
    funext s
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]

theorem local_tail_remainder_value_deriv_bound {n : ℕ} (i : Fin n)
    (TU TV RU RV : Fin n → ℝ → ℝ) (t : ℝ) {Cr Ct e : ℝ}
    (hCr : 0 ≤ Cr) (hCt : 0 ≤ Ct) (he : 0 ≤ e)
    (hRU : ∀ j, DifferentiableAt ℝ (RU j) t)
    (hRV : ∀ j, DifferentiableAt ℝ (RV j) t)
    (hTU : ∀ j ∈ Finset.univ.erase i, DifferentiableAt ℝ (TU j) t)
    (hTV : ∀ j ∈ Finset.univ.erase i, DifferentiableAt ℝ (TV j) t)
    (hR : ∀ j,
      |RU j t| + |RV j t| + |deriv (RU j) t| + |deriv (RV j) t| ≤ Cr * e)
    (hT : ∀ j ∈ Finset.univ.erase i,
      |TU j t| + |TV j t| + |deriv (TU j) t| + |deriv (TV j) t| ≤ Ct * e) :
    let U := fun s => -RU i s + ∑ j ∈ Finset.univ.erase i, (TU j s - RU j s)
    let V := fun s => -RV i s + ∑ j ∈ Finset.univ.erase i, (TV j s - RV j s)
    HasDerivAt U (deriv U t) t ∧ HasDerivAt V (deriv V t) t ∧
      |U t| + |V t| ≤ (Cr + n * (Ct + Cr)) * e ∧
      |deriv U t| + |deriv V t| ≤ (Cr + n * (Ct + Cr)) * e := by
  dsimp only
  have hd := local_tail_remainder_hasDerivAt i TU TV RU RV
    (fun j => deriv (TU j) t) (fun j => deriv (TV j) t)
    (fun j => deriv (RU j) t) (fun j => deriv (RV j) t) t
    (fun j => (hRU j).hasDerivAt)
    (fun j => (hRV j).hasDerivAt)
    (fun j hj => (hTU j hj).hasDerivAt)
    (fun j hj => (hTV j hj).hasDerivAt)
  have hownValue : |RU i t| + |RV i t| ≤ Cr * e := by
    linarith [hR i, abs_nonneg (deriv (RU i) t),
      abs_nonneg (deriv (RV i) t)]
  have hownDeriv : |deriv (RU i) t| + |deriv (RV i) t| ≤ Cr * e := by
    linarith [hR i, abs_nonneg (RU i t), abs_nonneg (RV i t)]
  have hotherValue : ∀ j ∈ Finset.univ.erase i,
      |TU j t - RU j t| + |TV j t - RV j t| ≤ (Ct + Cr) * e := by
    intro j hj
    have hsub := add_le_add (abs_sub (TU j t) (RU j t))
      (abs_sub (TV j t) (RV j t))
    nlinarith [hT j hj, hR j,
      abs_nonneg (deriv (TU j) t), abs_nonneg (deriv (TV j) t),
      abs_nonneg (deriv (RU j) t), abs_nonneg (deriv (RV j) t)]
  have hotherDeriv : ∀ j ∈ Finset.univ.erase i,
      |deriv (TU j) t - deriv (RU j) t| +
        |deriv (TV j) t - deriv (RV j) t| ≤ (Ct + Cr) * e := by
    intro j hj
    have hsub := add_le_add
      (abs_sub (deriv (TU j) t) (deriv (RU j) t))
      (abs_sub (deriv (TV j) t) (deriv (RV j) t))
    nlinarith [hT j hj, hR j,
      abs_nonneg (TU j t), abs_nonneg (TV j t),
      abs_nonneg (RU j t), abs_nonneg (RV j t)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd.1.deriv]
    exact hd.1
  · rw [hd.2.deriv]
    exact hd.2
  · exact finite_remainder_pair_bound i (add_nonneg hCt hCr) he
      (fun j => TU j t - RU j t) (fun j => TV j t - RV j t)
      (fun j => RU j t) (fun j => RV j t) hownValue hotherValue
  · rw [hd.1.deriv, hd.2.deriv]
    exact finite_remainder_pair_bound i (add_nonneg hCt hCr) he
      (fun j => deriv (TU j) t - deriv (RU j) t)
      (fun j => deriv (TV j) t - deriv (RV j) t)
      (fun j => deriv (RU j) t) (fun j => deriv (RV j) t)
      hownDeriv hotherDeriv

end RadialPower.Geometric
