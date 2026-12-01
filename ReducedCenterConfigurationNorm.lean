import ReducedCenterLocalInverse

set_option autoImplicit false
noncomputable section
namespace RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Conversion from the configuration supremum norm used by the parameter
space to its genuine Euclidean product norm. The constant depends only on
its finite dimension. -/
theorem configuration_euclidean_norm_bound (N:ℕ) :
    ∃K:ℝ, 1 ≤ K ∧ ∀ξ ξstar:Fin N→E,
      ‖WithLp.toLp 2 ξ-WithLp.toLp 2 ξstar‖ ≤ K*‖ξ-ξstar‖ := by
  let T: (Fin N→E) →L[ℝ] PiLp 2 (fun _:Fin N=>E):=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin N=>E)).symm.toContinuousLinearMap
  refine ⟨‖T‖+1,by linarith [norm_nonneg T],?_⟩
  intro ξ ξstar
  have he:T (ξ-ξstar)=WithLp.toLp 2 ξ-WithLp.toLp 2 ξstar:=by
    rw [map_sub];rfl
  rw [← he]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end RadialPower.ReducedEquations
