import LinearPhysicalTailDecomposition
import LinearMatchingParameterLimits

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace RadialPower.ProjectedLinear

open ProjectionCell LinearInverse

theorem scaled_concentration_power_tendsto_zero {p κ : ℕ → ℝ} {κ₀ k₀ k₁ η : ℝ}
    (hp : Tendsto p atTop atTop) (hκ : Tendsto κ atTop (𝓝 κ₀))
    (hκ₀ : 0 < κ₀) (hk₀ : 0 < k₀) (hκI : ∀n,κ n∈Icc k₀ k₁)
    (hp0 : ∀n,0<p n) (hη : 0 < η) :
    Tendsto (fun n=>p n*(Real.exp (-(p n*concentrationRate (κ n))))^η) atTop (𝓝 0) := by
  let ε : ℕ → ℝ := fun n => Real.exp (-(p n * concentrationRate (κ n)))
  let lam0 : ℝ := k₀ / (2 * (1 + k₁))
  have hk₁ : 0 < k₁ :=
    lt_of_lt_of_le hk₀ (le_trans (hκI 0).1 (hκI 0).2)
  have hlam0 : 0 < lam0 := by
    dsimp [lam0]
    positivity
  have ha : 0 < η / 2 := by positivity
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using
      (matching_scale_tendsto (ell := fun _ : ℕ => (0 : ℝ)) (E := 0)
        hp hκ hκ₀ (fun _ => by simp))
  have hhalf : Tendsto (fun n => (ε n) ^ (η / 2)) atTop (𝓝 0) :=
    hε.rpow_const_nhds_zero ha
  have hbound : ∀ n, p n * (ε n) ^ (η / 2) ≤ 1 / (lam0 * (η / 2)) := by
    intro n
    have hlam : lam0 ≤ concentrationRate (κ n) := by
      exact (concentrationRate_compact_bounds hk₀ (hκI n)).2.1
    have hb := exponential_power_inverse_bound (hp0 n) hlam0 hlam ha
    have hc := (le_div_iff₀ (hp0 n)).mp hb
    simpa only [ε, mul_comm] using hc
  apply squeeze_zero'
    (g := fun n => (1 / (lam0 * (η / 2))) * (ε n) ^ (η / 2))
  · exact Eventually.of_forall (fun n =>
      mul_nonneg (hp0 n).le (Real.rpow_nonneg (Real.exp_pos _).le _))
  · apply Eventually.of_forall
    intro n
    have hsplit : (ε n) ^ η = (ε n) ^ (η / 2) * (ε n) ^ (η / 2) := by
      rw [← Real.rpow_add (show 0 < ε n from Real.exp_pos _)]
      congr 1
      ring
    calc
      p n * (ε n) ^ η =
          (p n * (ε n) ^ (η / 2)) * (ε n) ^ (η / 2) := by
            rw [hsplit]
            ring
      _ ≤ (1 / (lam0 * (η / 2))) * (ε n) ^ (η / 2) :=
        mul_le_mul_of_nonneg_right (hbound n)
          (Real.rpow_nonneg (Real.exp_pos _).le _)
  · simpa using hhalf.const_mul (1 / (lam0 * (η / 2)))

end RadialPower.ProjectedLinear
