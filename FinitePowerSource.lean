import RadialShootingUniqueness
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

namespace RadialPower

def powerSource (m z : ℝ) : ℝ := (max (1+z/m) 0)^m

theorem powerSource_nonneg (m z : ℝ) : 0 ≤ powerSource m z :=
  Real.rpow_nonneg (le_max_right _ _) _

theorem powerSource_continuous {m : ℝ} (hm : 0 < m) : Continuous (powerSource m) := by
  exact ((continuous_const.add (continuous_id.div_const m)).max continuous_const).rpow_const
    (fun _ => Or.inr hm.le)

theorem powerSource_zero {m z : ℝ} (hm : 0 < m) (hz : z ≤ -m) : powerSource m z=0 := by
  have ht : 1+z/m ≤ 0 := by
    have hh : z/m ≤ -1 := (div_le_iff₀ hm).mpr (by linarith)
    linarith
  rw [powerSource,max_eq_right ht,Real.zero_rpow hm.ne']

theorem powerSource_pos {m z : ℝ} (hm : 0 < m) (hz : -m < z) : 0<powerSource m z := by
  have ht : 0<1+z/m := by
    have hh : -1 < z/m := (lt_div_iff₀ hm).mpr (by linarith)
    linarith
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le ht (le_max_left _ _)) _

theorem powerSource_at_zero (m : ℝ) : powerSource m 0=1 := by simp [powerSource]

theorem powerSource_mono {m : ℝ} (hm : 0 < m) : Monotone (powerSource m) := by
  intro x y hxy
  exact Real.rpow_le_rpow (le_max_right _ _)
    (max_le_max (add_le_add le_rfl (div_le_div_of_nonneg_right hxy hm.le)) le_rfl) hm.le

theorem powerSource_le_exp {m : ℝ} (hm : 0 < m) (z : ℝ) : powerSource m z ≤ Real.exp z := by
  by_cases hz : z ≤ -m
  · rw [powerSource_zero hm hz]
    exact (Real.exp_pos _).le
  have ht : 0<1+z/m := by
    have hh : -1 < z/m := (lt_div_iff₀ hm).mpr (by linarith [lt_of_not_ge hz])
    linarith
  rw [powerSource,max_eq_left ht.le,Real.rpow_def_of_pos ht]
  apply Real.exp_le_exp.mpr
  have hl := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos ht) hm.le
  have he : (1+z/m-1)*m=z := by field_simp; ring
  simpa only [he] using hl

theorem powerSource_lipschitz_below {m : ℝ} (hm : 1 < m) (A : ℝ) :
    ∃ L : ℝ, 0≤L ∧ ∀ x ≤ A, ∀ y ≤ A,
      |powerSource m x-powerSource m y| ≤ L*|x-y| := by
  let B := max (1+A/m) 0
  let C := m*B^(m-1)
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  have hC : 0≤C := mul_nonneg hm0.le (Real.rpow_nonneg (le_max_right _ _) _)
  refine ⟨C/m,div_nonneg hC hm0.le,?_⟩
  intro x hx y hy
  have hxB : max (1+x/m) 0 ∈ Icc 0 B :=
    ⟨le_max_right _ _,max_le_max (add_le_add le_rfl (div_le_div_of_nonneg_right hx hm0.le)) le_rfl⟩
  have hyB : max (1+y/m) 0 ∈ Icc 0 B :=
    ⟨le_max_right _ _,max_le_max (add_le_add le_rfl (div_le_div_of_nonneg_right hy hm0.le)) le_rfl⟩
  have hh := (convex_Icc (0:ℝ) B).norm_image_sub_le_of_norm_hasDerivWithin_le (C := C)
    (fun t (_ : t ∈ Icc 0 B) => (Real.hasDerivAt_rpow_const (x := t) (Or.inr hm.le)).hasDerivWithinAt)
    (fun t ht => ?_) hyB hxB
  · rw [Real.norm_eq_abs,Real.norm_eq_abs] at hh
    have hmax := abs_max_sub_max_le_abs (1+x/m) (1+y/m) 0
    have he : (1+x/m)-(1+y/m)=(x-y)/m := by ring
    rw [he,abs_div,abs_of_pos hm0] at hmax
    calc
      |powerSource m x-powerSource m y| ≤ C*|max (1+x/m) 0-max (1+y/m) 0| := hh
      _ ≤ C*(|x-y|/m) := mul_le_mul_of_nonneg_left hmax hC
      _ = (C/m)*|x-y| := by ring
  · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hm0.le (Real.rpow_nonneg ht.1 _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 (by linarith)) hm0.le

theorem powerSource_clipped_lipschitz {m : ℝ} (hm : 1 < m) (A : ℝ) :
    ∃ L : ℝ, 0≤L ∧ ∀ x y,
      |powerSource m (min x A)-powerSource m (min y A)| ≤ L*|x-y| := by
  obtain ⟨L,hL,hb⟩ := powerSource_lipschitz_below hm A
  refine ⟨L,hL,?_⟩
  intro x y
  apply (hb (min x A) (min_le_right _ _) (min y A) (min_le_right _ _)).trans
  have hh := abs_min_sub_min_le_max x A y A
  simp only [sub_self,abs_zero] at hh
  rw [max_eq_left (abs_nonneg (x-y))] at hh
  exact mul_le_mul_of_nonneg_left hh hL

end RadialPower

#print axioms RadialPower.powerSource_nonneg
#print axioms RadialPower.powerSource_continuous
#print axioms RadialPower.powerSource_zero
#print axioms RadialPower.powerSource_pos
#print axioms RadialPower.powerSource_at_zero
#print axioms RadialPower.powerSource_mono
#print axioms RadialPower.powerSource_le_exp
#print axioms RadialPower.powerSource_lipschitz_below
#print axioms RadialPower.powerSource_clipped_lipschitz
