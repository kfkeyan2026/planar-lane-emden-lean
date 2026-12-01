import TransportCoordinateIdentification
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

noncomputable section

open scoped BigOperators

namespace RadialPower.ReducedC1

open RadialPower.Matching

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Decomposition into the manuscript's configuration coordinate directions. -/
lemma configuration_coordinate_decomposition
    {N : ℕ} (v : Fin N → Plane) :
    v = ∑ i : Fin N, ∑ k : Fin 2,
      ((v i) k) • configurationCoordinateDirection i k := by
  classical
  funext j
  have hj (i : Fin N) (k : Fin 2) (hij : i ≠ j) :
      configurationCoordinateDirection i k j = 0 := by
    simp [configurationCoordinateDirection, Ne.symm hij]
  have hrepr :
      (∑ k : Fin 2,
        ((v j) k) • EuclideanSpace.basisFun (Fin 2) ℝ k) = v j := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (v j)
  calc
    v j = ∑ k : Fin 2,
        ((v j) k) • EuclideanSpace.basisFun (Fin 2) ℝ k :=
      hrepr.symm
    _ = (∑ i : Fin N, ∑ k : Fin 2,
        ((v i) k) • configurationCoordinateDirection i k) j := by
      rw [Finset.sum_apply]
      rw [Finset.sum_eq_single j]
      · simp only [Finset.sum_apply, Pi.smul_apply,
          configurationCoordinateDirection, Pi.single_apply, ite_true]
      · intro i _ hij
        rw [Finset.sum_apply]
        apply Finset.sum_eq_zero
        intro k _
        rw [Pi.smul_apply, hj i k hij, smul_zero]
      · intro h
        exact (h (Finset.mem_univ j)).elim

/-- Coordinate bounds control every configuration vector in the sup norm. -/
lemma configuration_application_norm_of_coordinate_bounds
    {N : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : (Fin N → Plane) →L[ℝ] Y)
    {B : ℝ} (_hB : 0 ≤ B)
    (hb : ∀ i : Fin N, ∀ k : Fin 2,
      ‖L (configurationCoordinateDirection i k)‖ ≤ B) :
    ∀ v : Fin N → Plane,
      ‖L v‖ ≤ ((2 * (N : ℝ)) * B) * ‖v‖ := by
  classical
  intro v
  have hcoord (i : Fin N) (k : Fin 2) :
      ‖(v i) k‖ ≤ ‖v‖ :=
    (PiLp.norm_apply_le (v i) k).trans (norm_le_pi_norm v i)
  have hterm (i : Fin N) (k : Fin 2) :
      ‖((v i) k) • L (configurationCoordinateDirection i k)‖
        ≤ ‖v‖ * B := by
    rw [norm_smul]
    exact mul_le_mul (hcoord i k) (hb i k)
      (norm_nonneg _) (norm_nonneg v)
  have hmap :
      L v = ∑ i : Fin N, ∑ k : Fin 2,
        ((v i) k) • L (configurationCoordinateDirection i k) := by
    calc
      L v = L (∑ i : Fin N, ∑ k : Fin 2,
          ((v i) k) • configurationCoordinateDirection i k) :=
        congrArg L (configuration_coordinate_decomposition v)
      _ = ∑ i : Fin N, ∑ k : Fin 2,
          ((v i) k) • L (configurationCoordinateDirection i k) := by
        simp only [map_sum, map_smul]
  calc
    ‖L v‖ =
        ‖∑ i : Fin N, ∑ k : Fin 2,
          ((v i) k) • L (configurationCoordinateDirection i k)‖ := by
      rw [hmap]
    _ ≤ ∑ i : Fin N,
        ‖∑ k : Fin 2,
          ((v i) k) • L (configurationCoordinateDirection i k)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : Fin N, ∑ k : Fin 2,
        ‖((v i) k) • L (configurationCoordinateDirection i k)‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact norm_sum_le _ _
    _ ≤ ∑ i : Fin N, ∑ _k : Fin 2, ‖v‖ * B := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      exact hterm i k
    _ = ((2 * (N : ℝ)) * B) * ‖v‖ := by
      simp only [Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Coordinate estimates imply a bound on the full configuration operator norm. -/
theorem configuration_operator_norm_of_coordinate_bounds
    {N : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : (Fin N → Plane) →L[ℝ] Y)
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i : Fin N, ∀ k : Fin 2,
      ‖L (configurationCoordinateDirection i k)‖ ≤ B) :
    ‖L‖ ≤ (2 * (N : ℝ)) * B := by
  apply L.opNorm_le_bound
    (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg N)) hB)
  exact configuration_application_norm_of_coordinate_bounds L hB hb

end RadialPower.ReducedC1
