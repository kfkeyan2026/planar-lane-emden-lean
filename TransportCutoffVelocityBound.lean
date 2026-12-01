import TransportTestingCutoff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RadialPower.Matching
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem configurationTransportVelocity_norm_le {n : ℕ} {ζ : ℝ → ℝ}
    (hζ : ∀ r≥0, |ζ r|≤1) (ξ v : Fin n → Plane) (hv : ‖v‖≤1) (x : Plane) :
    ‖configurationTransportVelocity ζ ξ v x‖≤(n:ℝ) := by
  classical
  unfold configurationTransportVelocity
  calc
    _ ≤ ∑i, ‖ζ ‖x-ξ i‖ • v i‖ := norm_sum_le _ _
    _ ≤ ∑_i : Fin n, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul (hζ _ (norm_nonneg _)) ((norm_le_pi_norm v i).trans hv)
        (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
    _ = _ := by simp

end RadialPower.Matching
