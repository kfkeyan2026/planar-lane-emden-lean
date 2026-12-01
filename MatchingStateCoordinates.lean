import MatchingResidualBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RadialPower.Matching
open C1Algebra
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def stateCoordinate {n : ℕ} (i : Fin n) (L : (ℝ×ℝ) →L[ℝ] ℝ) :
    (H×(Fin n → ℝ×ℝ)) →L[ℝ] ℝ :=
  L.comp ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ H (Fin n → ℝ×ℝ)))

theorem stateCoordinate_norm_le {n : ℕ} (i : Fin n) (L : (ℝ×ℝ) →L[ℝ] ℝ)
    (hL : ‖L‖≤1) : ‖stateCoordinate (H := H) i L‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  change ‖L (y.2 i)‖≤1*‖y‖
  rw [one_mul]
  exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans
    (by simpa only [one_mul] using (norm_le_pi_norm y.2 i).trans (norm_snd_le y)))

theorem stateCoordinate_boundAt {n : ℕ} (i : Fin n) (L : (ℝ×ℝ) →L[ℝ] ℝ)
    (hL : ‖L‖≤1) {x : H×(Fin n → ℝ×ℝ)} {S : ℝ} (hS : 1≤S) (hx : ‖x.2‖≤S) :
    BoundAt (stateCoordinate i L) x S := by
  refine ⟨(stateCoordinate (H := H) i L).hasFDerivAt.differentiableAt,?_,?_⟩
  · change |L (x.2 i)|≤S
    exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans
      (by simpa only [one_mul] using (norm_le_pi_norm x.2 i).trans hx))
  · have hd : fderiv ℝ (stateCoordinate (H := H) i L) x=stateCoordinate (H := H) i L :=
      (stateCoordinate (H := H) i L).hasFDerivAt.fderiv
    rw [hd]
    exact (stateCoordinate_norm_le i L hL).trans hS

theorem coefficient_projection_norm_le (L K : (ℝ×ℝ) →L[ℝ] ℝ)
    (hL : ‖L‖≤1) (hK : ‖K‖≤1) :
    ‖L.comp (ContinuousLinearMap.fst ℝ (ℝ×ℝ) (ℝ×ℝ))‖≤1 ∧
    ‖K.comp (ContinuousLinearMap.snd ℝ (ℝ×ℝ) (ℝ×ℝ))‖≤1 := by
  constructor
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hL (ContinuousLinearMap.norm_fst_le _ _ _) (norm_nonneg _) zero_le_one).trans
        (by norm_num))
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hK (ContinuousLinearMap.norm_snd_le _ _ _) (norm_nonneg _) zero_le_one).trans
        (by norm_num))

end RadialPower.Matching
