import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section

namespace RadialPower.Nondegenerate

theorem kernel_zero_of_augmented_inverse_and_tangents
    {X Y C : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (L : X →L[ℝ] Y) (Q : C →L[ℝ] Y)
    (T : C →L[ℝ] X) (M : X →L[ℝ] C)
    (E D : C ≃L[ℝ] C)
    (hE : ∀ t, M (T t) = E t)
    (hT : ∀ t, L (T t) = Q (D t))
    (haug : ∀ w c, L w = Q c → M w = 0 → w = 0 ∧ c = 0) :
    ∀ w, L w = 0 → w = 0 := by
  intro w hw
  let t : C := E.symm (M w)
  have hEt : E t = M w := by
    exact E.apply_symm_apply (M w)
  have hMw0 : M (w - T t) = 0 := by
    rw [map_sub, hE, hEt, sub_self]
  have hLw0 : L (w - T t) = Q (-(D t)) := by
    simp only [map_sub, hw, hT, map_neg, zero_sub]
  have hz : w - T t = 0 ∧ -(D t) = 0 :=
    haug (w - T t) (-(D t)) hLw0 hMw0
  have hDt : D t = 0 := by
    simpa only [neg_eq_zero] using hz.2
  have ht : t = 0 := by
    apply D.injective
    simpa only [map_zero] using hDt
  simpa only [ht, map_zero, sub_zero] using hz.1

theorem injective_of_augmented_inverse_and_tangents
    {X Y C : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (L : X →L[ℝ] Y) (Q : C →L[ℝ] Y)
    (T : C →L[ℝ] X) (M : X →L[ℝ] C)
    (E D : C ≃L[ℝ] C)
    (hE : ∀ t, M (T t) = E t)
    (hT : ∀ t, L (T t) = Q (D t))
    (haug : ∀ w c, L w = Q c → M w = 0 → w = 0 ∧ c = 0) :
    Function.Injective L := by
  intro x y hxy
  have hLsub : L (x - y) = 0 := by
    simp only [map_sub, hxy, sub_self]
  have hsub : x - y = 0 :=
    kernel_zero_of_augmented_inverse_and_tangents
      L Q T M E D hE hT haug (x - y) hLsub
  exact sub_eq_zero.mp hsub

end RadialPower.Nondegenerate
