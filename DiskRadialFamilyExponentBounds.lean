import DiskDirichletUniqueness
import PositivePowerLogSmooth
import Mathlib.Analysis.Normed.Group.Bounded

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace DiskRadialFamily

theorem positivePower_eq_logZero {p : ℝ} (hp : 0 < p) (x : ℝ) :
    positivePower p x=PowerParameter.positivePowerLog 0 (x,p) := by
  by_cases hx : 0 < x
  · simp [positivePower,PowerParameter.positivePowerLog,hx,max_eq_left hx.le]
  · simp [positivePower,PowerParameter.positivePowerLog,hx,max_eq_right (le_of_not_gt hx),Real.zero_rpow hp.ne']

/-- Uniform variation of the exponent for every argument below a fixed upper
bound, including all negative arguments and the zero threshold. -/
theorem positivePower_exponent_lipschitz {p : ℝ} (hp : 0 < p) (A : ℝ) :
    ∃ L ≥ 0, ∀ m ∈ Icc (p/2) (p+1), ∀ x ≤ A,
      |positivePower m x-positivePower p x| ≤ L*|m-p| := by
  let K : Set (ℝ × ℝ) := Icc 0 (max A 0) ×ˢ Icc (p/2) (p+1)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hc : ContinuousOn (PowerParameter.positivePowerLog 1) K := by
    intro z hz
    exact (PowerParameter.positivePowerLog_continuousAt 1 (by
      have hh : p/2 ≤ z.2 := hz.2.1
      linarith)).continuousWithinAt
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro m hm x hx
  let y := max x 0
  have hy : y ∈ Icc 0 (max A 0) := ⟨le_max_right _ _,max_le_max hx le_rfl⟩
  have hpI : p ∈ Icc (p/2) (p+1) := ⟨by linarith,by linarith⟩
  have hm0 : 0 < m := lt_of_lt_of_le (by linarith) hm.1
  have hh := (convex_Icc (p/2) (p+1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C:=max M 0)
    (fun t (_ : t ∈ Icc (p/2) (p+1)) => (PowerParameter.positivePowerLog_hasDerivAt_p 0 y t).hasDerivWithinAt)
    (fun t ht => (hM (y,t) ⟨hy,ht⟩).trans (le_max_left _ _)) hpI hm
  rw [Real.norm_eq_abs,Real.norm_eq_abs,←positivePower_eq_logZero hm0,←positivePower_eq_logZero hp] at hh
  simpa only [positivePower,y,max_self,max_assoc] using hh

/-- The two sources have a common true local Lipschitz estimate in both
exponent and value, derived from the joint power-log calculus. -/
theorem positivePower_joint_bound {p : ℝ} (hp : 1 < p) (A : ℝ) :
    ∃ L ≥ 0, ∀ m ∈ Icc (p/2) (p+1), ∀ x ≤ A, ∀ y ≤ A,
      |positivePower m x-positivePower p y| ≤
        L*|m-p|+sourceLipschitzConstant p A hp*|x-y| := by
  obtain ⟨L,hL,hb⟩ := positivePower_exponent_lipschitz (lt_trans zero_lt_one hp) A
  refine ⟨L,hL,?_⟩
  intro m hm x hx y hy
  exact (abs_sub_le (positivePower m x) (positivePower p x) (positivePower p y)).trans
    (add_le_add (hb m hm x hx) ((sourceLipschitzConstant_spec p A hp).2 x hx y hy))

end DiskRadialFamily
#print axioms DiskRadialFamily.positivePower_eq_logZero
#print axioms DiskRadialFamily.positivePower_exponent_lipschitz
#print axioms DiskRadialFamily.positivePower_joint_bound
