import RadialNonnegativeProperties
import RadialPositiveFlux

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace DiskRadialFamily

def positivePower (m x : ℝ) : ℝ := (max x 0)^m

theorem positivePower_nonneg (m x : ℝ) : 0 ≤ positivePower m x :=
  Real.rpow_nonneg (le_max_right _ _) _

theorem positivePower_continuous {m : ℝ} (hm : 0 < m) : Continuous (positivePower m) :=
  (continuous_id.max continuous_const).rpow_const (fun _ => Or.inr hm.le)

theorem positivePower_pos {m x : ℝ} (hx : 0 < x) : 0 < positivePower m x :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le hx (le_max_left _ _)) _

theorem positivePower_mono {m : ℝ} (hm : 0 ≤ m) : Monotone (positivePower m) := by
  intro x y hxy
  exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max hxy le_rfl) hm

theorem positivePower_lipschitz_below {m : ℝ} (hm : 1 < m) (A : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ≤ A, ∀ y ≤ A,
      |positivePower m x-positivePower m y| ≤ L*|x-y| := by
  let B := max A 0
  let C := m*B^(m-1)
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  have hC : 0 ≤ C := mul_nonneg hm0.le (Real.rpow_nonneg (le_max_right _ _) _)
  refine ⟨C,hC,?_⟩
  intro x hx y hy
  have hxB : max x 0 ∈ Icc 0 B := ⟨le_max_right _ _,max_le_max hx le_rfl⟩
  have hyB : max y 0 ∈ Icc 0 B := ⟨le_max_right _ _,max_le_max hy le_rfl⟩
  have hh := (convex_Icc (0:ℝ) B).norm_image_sub_le_of_norm_hasDerivWithin_le (C := C)
    (fun t (_ : t ∈ Icc 0 B) => (Real.hasDerivAt_rpow_const (x := t) (Or.inr hm.le)).hasDerivWithinAt)
    (fun t ht => ?_) hyB hxB
  · rw [Real.norm_eq_abs,Real.norm_eq_abs] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs x y 0) hC)
  · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hm0.le (Real.rpow_nonneg ht.1 _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 (by linarith)) hm0.le

def sourceLipschitzConstant (m A : ℝ) (hm : 1 < m) : ℝ :=
  (positivePower_lipschitz_below hm A).choose

theorem sourceLipschitzConstant_spec (m A : ℝ) (hm : 1 < m) :
    0 ≤ sourceLipschitzConstant m A hm ∧ ∀ x ≤ A, ∀ y ≤ A,
      |positivePower m x-positivePower m y| ≤ sourceLipschitzConstant m A hm*|x-y| :=
  (positivePower_lipschitz_below hm A).choose_spec

theorem positivePower_clipped_lipschitz {m : ℝ} (hm : 1 < m) (A x y : ℝ) :
    |positivePower m (min x A)-positivePower m (min y A)| ≤
      sourceLipschitzConstant m A hm*|x-y| := by
  apply ((sourceLipschitzConstant_spec m A hm).2
    (min x A) (min_le_right _ _) (min y A) (min_le_right _ _)).trans
  have hh := abs_min_sub_min_le_max x A y A
  simp only [sub_self,abs_zero,max_eq_left (abs_nonneg (x-y))] at hh
  exact mul_le_mul_of_nonneg_left hh (sourceLipschitzConstant_spec m A hm).1

end DiskRadialFamily
#print axioms DiskRadialFamily.positivePower_lipschitz_below
#print axioms DiskRadialFamily.positivePower_clipped_lipschitz
