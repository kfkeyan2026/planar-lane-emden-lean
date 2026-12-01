import LinearActualCompleteInverseFamily

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open scoped RealInnerProductSpace
namespace RadialPower.ReducedEquations
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual cross stress tensor of two scalar functions applied to a
normal vector, written in terms of their two physical gradients. -/
def crossStress (a b n : E) : E :=
  ⟪b,n⟫ • a + ⟪a,n⟫ • b - ⟪a,b⟫ • n

theorem crossStress_add_left (a a' b n : E) :
    crossStress (a+a') b n=crossStress a b n+crossStress a' b n := by
  simp only [crossStress,inner_add_left,add_smul,smul_add]
  module

theorem crossStress_add_right (a b b' n : E) :
    crossStress a (b+b') n=crossStress a b n+crossStress a b' n := by
  simp only [crossStress,inner_add_right,inner_add_left,add_smul,smul_add]
  module

theorem crossStress_sub_left (a a' b n : E) :
    crossStress (a-a') b n=crossStress a b n-crossStress a' b n := by
  simp only [crossStress,inner_sub_left,sub_smul,smul_sub]
  module

theorem crossStress_sub_right (a b b' n : E) :
    crossStress a (b-b') n=crossStress a b n-crossStress a b' n := by
  simp only [crossStress,inner_sub_right,inner_sub_left,sub_smul,smul_sub]
  module

/-- The exact pole/regular decomposition gives the correct sign and factor
of both mixed terms before any limiting circle integral is taken. -/
theorem crossStress_radial_decomposition (a b : ℝ) (u v n : E) (hn : ‖n‖=1) :
    crossStress (a • n+u) (b • n+v) n =
      (a*b) • n+a • v+b • u+crossStress u v n := by
  have hnn : ⟪n,n⟫=(1:ℝ) := by rw [real_inner_self_eq_norm_sq,hn]; norm_num
  simp only [crossStress,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,hnn,mul_one,add_smul,smul_add,smul_smul]
  rw [real_inner_comm n v,real_inner_comm n u]
  module

theorem crossStress_norm_le (a b n : E) :
    ‖crossStress a b n‖ ≤ 3*‖a‖*‖b‖*‖n‖ := by
  have h1 : ‖⟪b,n⟫ • a‖ ≤ ‖b‖*‖n‖*‖a‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_inner_le_norm b n) (norm_nonneg a)
  have h2 : ‖⟪a,n⟫ • b‖ ≤ ‖a‖*‖n‖*‖b‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_inner_le_norm a n) (norm_nonneg b)
  have h3 : ‖⟪a,b⟫ • n‖ ≤ ‖a‖*‖b‖*‖n‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_inner_le_norm a b) (norm_nonneg n)
  have h := (norm_sub_le (⟪b,n⟫ • a+⟪a,n⟫ • b) (⟪a,b⟫ • n)).trans
    (add_le_add (norm_add_le (⟪b,n⟫ • a) (⟪a,n⟫ • b)) le_rfl)
  change ‖crossStress a b n‖ ≤ _ at h
  nlinarith [h,h1,h2,h3]

/-- Quantitative continuity of the physical stress, used for the original
O(log p/p) reduced-force error after the gradient estimates are supplied. -/
theorem crossStress_difference_norm_le (a b a₀ b₀ n : E) :
    ‖crossStress a b n-crossStress a₀ b₀ n‖ ≤
      3*(‖a-a₀‖*‖b‖+‖a₀‖*‖b-b₀‖)*‖n‖ := by
  have he : crossStress a b n-crossStress a₀ b₀ n =
      crossStress (a-a₀) b n+crossStress a₀ (b-b₀) n := by
    rw [crossStress_sub_left,crossStress_sub_right]
    abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add (crossStress_norm_le _ _ _)
    (crossStress_norm_le _ _ _)).trans_eq (by ring))

end RadialPower.ReducedEquations
