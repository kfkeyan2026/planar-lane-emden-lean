import BoundedGapSymmetricTail
import LargeRatioCorrectorCompactBounds

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

/-- The genuine shooting order supplies the two scalar barriers for every
large ratio. No endpoint profile estimate is assumed. -/
theorem prescribed_ratio_profile_order {κ r : ℝ} (hκ : 1 ≤ κ) (hr : 0 ≤ r) :
    let s := massRatioParameter globalSolution κ
    s ≤ 0 ∧ (globalSolution s).u r ≤ equalProfile r ∧
      equalProfile r ≤ (globalSolution s).v r ∧ (globalSolution s).v r ≤ 0 := by
  let s := massRatioParameter globalSolution κ
  have hs : s ≤ 0 := by
    have h := (massRatioParameter_strictAnti globalSolution).antitoneOn
      (by norm_num : (1:ℝ)∈Ioi 0) (show κ∈Ioi 0 by change 0<κ;linarith) hκ
    simpa only [RadialPower.BoundedGap.actual_shape_at_one] using h
  have hv := ((globalSolution s).decrease_and_tendsto.2.2.1 r hr).2
  refine ⟨hs,?_,?_,hv⟩
  · rcases lt_or_eq_of_le hs with hs | hs
    · rcases lt_or_eq_of_le hr with hr | hr
      · have h := ((solution_ordering (globalSolution s) equalSolution hs).1 r hr).1
        change 0-s < equalProfile r-(globalSolution s).u r at h
        linarith
      · subst r
        simpa only [Solution.initial_u,equalProfile,zero_pow (by decide : (2:ℕ)≠0),
          zero_div,add_zero,Real.log_one,mul_zero] using hs.le
    · change (globalSolution s).u r ≤ equalProfile r
      rw [hs]
      exact (RadialPower.BoundedGap.actual_symmetric_profile hr).1.le
  · rcases lt_or_eq_of_le hs with hs | hs
    · rcases lt_or_eq_of_le hr with hr | hr
      · have h := ((solution_ordering (globalSolution s) equalSolution hs).1 r hr).2
        change 0 < (globalSolution s).v r-equalProfile r at h
        linarith
      · subst r
        simp only [Solution.initial_v,equalProfile,zero_pow (by decide : (2:ℕ)≠0),
          zero_div,add_zero,Real.log_one,mul_zero,le_refl]
    · change equalProfile r ≤ (globalSolution s).v r
      rw [hs]
      exact (RadialPower.BoundedGap.actual_symmetric_profile hr).2.ge

/-- Logarithmic-radius bounds follow from the explicit scalar profile and
the actual shooting comparison, uniformly up to the shooting endpoint. -/
theorem prescribed_ratio_log_profile_bounds {κ t : ℝ} (hκ : 1 ≤ κ) (ht : 0 ≤ t) :
    let sol := globalSolution (massRatioParameter globalSolution κ)
    sol.u (Real.exp t) ≤ 2*Real.log 8-4*t ∧
      |sol.v (Real.exp t)| ≤ 2*Real.log 2+4*t := by
  have he := Real.exp_pos t
  have he1 : 1 ≤ Real.exp t := Real.one_le_exp_iff.mpr ht
  have ho := prescribed_ratio_profile_order hκ he.le
  have h1 : 0 < 1+(Real.exp t)^2/8 := by positivity
  have he2 : (Real.exp t)^2 = Real.exp (2*t) := by
    rw [show 2*t=t+t by ring,Real.exp_add,pow_two]
  have hlo : Real.log ((Real.exp t)^2/8) ≤ Real.log (1+(Real.exp t)^2/8) :=
    Real.log_le_log (by positivity) (by linarith)
  have hhi : Real.log (1+(Real.exp t)^2/8) ≤ Real.log (2*(Real.exp t)^2) :=
    Real.log_le_log h1 (by nlinarith [sq_nonneg (Real.exp t-1)])
  rw [Real.log_div (by positivity) (by norm_num),he2,Real.log_exp] at hlo
  rw [Real.log_mul (by norm_num) (by positivity),he2,Real.log_exp] at hhi
  constructor
  · have hh := ho.2.1
    dsimp only [equalProfile] at hh
    rw [he2] at hh
    linarith
  · rw [abs_of_nonpos ho.2.2.2]
    have hh := ho.2.2.1
    dsimp only [equalProfile] at hh
    rw [he2] at hh
    linarith

/-- The coefficient multiplying the first component decays uniformly;
the quadratic inhomogeneous term has a genuine integrable exponential bound. -/
theorem prescribed_ratio_log_u_coefficients {κ t : ℝ} (hκ : 1 ≤ κ) (ht : 0 ≤ t) :
    let U := (globalSolution (massRatioParameter globalSolution κ)).u (Real.exp t)
    Real.exp (U+2*t) ≤ Real.exp (2*Real.log 8)*Real.exp (-2*t) ∧
      Real.exp (U+2*t)*U^2/(2*κ) ≤
        (16*Real.exp ((3/2)*Real.log 8))*Real.exp (-t) := by
  let U := (globalSolution (massRatioParameter globalSolution κ)).u (Real.exp t)
  have hu := (prescribed_ratio_log_profile_bounds hκ ht).1
  have hu0 : U ≤ 0 := by
    have hh := prescribed_ratio_profile_order hκ (Real.exp_pos t).le
    exact ((globalSolution (massRatioParameter globalSolution κ)).decrease_and_tendsto.2.2.1
      (Real.exp t) (Real.exp_pos t).le).1.trans hh.1
  constructor
  · rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp only [U] at *;linarith)
  · have hs := Real.pow_div_factorial_le_exp (-U/4) (show 0 ≤ -U/4 by linarith) 2
    norm_num at hs
    have hs' : U^2*Real.exp (U/4) ≤ 32 := by
      have hm := mul_le_mul_of_nonneg_right hs (Real.exp_pos (U/4)).le
      have he : Real.exp (-U/4)*Real.exp (U/4)=1 := by
        rw [←Real.exp_add,show -U/4+U/4=0 by ring,Real.exp_zero]
      rw [he] at hm
      nlinarith
    have he : Real.exp ((3/4)*U+2*t) ≤
        Real.exp ((3/2)*Real.log 8)*Real.exp (-t) := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp only [U] at *
      linarith
    have hid : Real.exp (U+2*t)*U^2 =
        (U^2*Real.exp (U/4))*Real.exp ((3/4)*U+2*t) := by
      rw [mul_assoc,←Real.exp_add]
      rw [show U/4+((3/4)*U+2*t)=U+2*t by ring]
      ring
    have hbound : Real.exp (U+2*t)*U^2 ≤
        32*(Real.exp ((3/2)*Real.log 8)*Real.exp (-t)) := by
      rw [hid]
      exact (mul_le_mul_of_nonneg_right hs' (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left he (by norm_num))
    have hk : 0 < 2*κ := by linarith
    apply (div_le_iff₀ hk).mpr
    nlinarith [Real.exp_pos ((3/2)*Real.log 8),Real.exp_pos (-t),
      mul_nonneg (show 0≤κ-1 by linarith)
        (show 0≤Real.exp ((3/2)*Real.log 8)*Real.exp (-t) by positivity)]

end RadialShooting.LargeRatioCorrector
