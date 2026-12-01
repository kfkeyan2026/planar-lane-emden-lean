import TransportResidualDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open scoped BigOperators

namespace RadialPower.Residual

theorem source_residual_deriv_split {n : ℕ} {p t₀ : ℝ} (hp : 1 < p)
    {u : Fin n → ℝ → ℝ} {v : ℝ → ℝ}
    (hu : ∀ j, DifferentiableAt ℝ (u j) t₀) (hv : DifferentiableAt ℝ v t₀)
    (i : Fin n) :
    deriv (fun t => (∑ j, (max (u j t) 0)^p) - (v t)^p) t₀ =
      -deriv (fun t => (v t)^p-(max (u i t) 0)^p) t₀ +
        ∑ j ∈ Finset.univ.erase i, deriv (fun t => (max (u j t) 0)^p) t₀ := by
  classical
  have hd (j : Fin n) :
      HasDerivAt (fun t => (max (u j t) 0)^p)
        (p * (max (u j t₀) 0)^(p - 1) * deriv (u j) t₀) t₀ := by
    convert! (positive_part_power_hasDerivAt hp (u j t₀)).comp t₀
      (hu j).hasDerivAt using 1
  have hvp :
      HasDerivAt (fun t => (v t)^p)
        (deriv v t₀ * p * (v t₀)^(p - 1)) t₀ :=
    hv.hasDerivAt.rpow_const (Or.inr hp.le)
  have hres := finite_source_residual_hasDerivAt hp
    (fun j => (hu j).hasDerivAt) hv.hasDerivAt
  have hdiff := hvp.sub (hd i)
  change HasDerivAt (fun t => (v t)^p-(max (u i t) 0)^p) _ t₀ at hdiff
  have he (j : Fin n) :
      deriv (fun t => (max (u j t) 0)^p) t₀ =
        p * (max (u j t₀) 0)^(p - 1) * deriv (u j) t₀ :=
    (hd j).deriv
  rw [hres.deriv, hdiff.deriv]
  simp_rw [he]
  rw [finite_source_difference_split
    (fun j => p * (max (u j t₀) 0)^(p - 1) * deriv (u j) t₀)
    (p * (v t₀)^(p - 1) * deriv v t₀) i]
  ring

theorem paired_finite_sum_bound {n : ℕ} (S : Finset (Fin n))
    (a b : Fin n → ℝ) {C : ℝ}
    (h : ∀ j ∈ S, |a j|+|b j| ≤ C) :
    |∑ j ∈ S, a j|+|∑ j ∈ S, b j| ≤ (S.card : ℝ)*C := by
  classical
  calc
    |∑ j ∈ S, a j| + |∑ j ∈ S, b j| ≤
        (∑ j ∈ S, |a j|) + (∑ j ∈ S, |b j|) :=
      add_le_add (Finset.abs_sum_le_sum_abs _ _)
        (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ j ∈ S, (|a j| + |b j|) := by
      rw [Finset.sum_add_distrib]
    _ ≤ ∑ _j ∈ S, C :=
      Finset.sum_le_sum h
    _ = (S.card : ℝ) * C := by
      simp

end RadialPower.Residual
