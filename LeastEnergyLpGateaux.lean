import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace PlanarPDE.LeastEnergy

private lemma abs_line_coefficient
    {p : ℝ} (hp : 1 < p) (u v : ℝ) :
    |(p * |u| ^ (p - 2) * u) * v| =
      p * |u| ^ (p - 1) * |v| := by
  have hp0 : 0 < p := by linarith
  have hpow : |u| ^ (p - 2) * |u| = |u| ^ (p - 1) := by
    by_cases hu : u = 0
    · subst u
      have hpm : p - 1 ≠ 0 := by linarith
      simp [Real.zero_rpow hpm]
    · have hu0 : 0 < |u| := abs_pos.mpr hu
      calc
        |u| ^ (p - 2) * |u| =
            |u| ^ (p - 2) * |u| ^ (1 : ℝ) := by
              rw [Real.rpow_one]
        _ = |u| ^ ((p - 2) + 1) := (Real.rpow_add hu0 _ _).symm
        _ = |u| ^ (p - 1) := by
          congr 1
          ring
  calc
    |(p * |u| ^ (p - 2) * u) * v| =
        p * (|u| ^ (p - 2) * |u|) * |v| := by
          simp only [abs_mul, abs_of_pos hp0,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) (p - 2))]
          ring
    _ = p * |u| ^ (p - 1) * |v| := by rw [hpow]

theorem hasDerivAt_integral_abs_rpow_line
    {X : Type*} [MeasurableSpace X] (mu : Measure X)
    {p : ℝ} (hp : 1 < p) {f h : X → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) mu)
    (hh : MemLp h (ENNReal.ofReal p) mu) :
    Integrable (fun x => (p * |f x| ^ (p-2) * f x) * h x) mu ∧
      HasDerivAt (fun t : ℝ => ∫ x, |f x+t*h x| ^ p ∂mu)
        (∫ x, (p * |f x| ^ (p-2) * f x) * h x ∂mu) 0 := by
  have hp0 : 0 < p := by linarith
  have hm : 0 < p - 1 := by linarith
  let b : X → ℝ := fun x => |f x| + |h x|
  have hb_nonneg (x : X) : 0 ≤ b x :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hb : MemLp b (ENNReal.ofReal p) mu := by
    convert! hf.norm.add hh.norm using 1
  have hbp :
      MemLp (fun x => b x ^ (p - 1))
        (ENNReal.ofReal (p / (p - 1))) mu := by
    have hr := hb.norm_rpow_div (ENNReal.ofReal (p - 1))
    have he :
        (fun x => ‖b x‖ ^ (ENNReal.ofReal (p - 1)).toReal) =
          (fun x => b x ^ (p - 1)) := by
      funext x
      rw [ENNReal.toReal_ofReal (le_of_lt hm),
        Real.norm_eq_abs, abs_of_nonneg (hb_nonneg x)]
    rw [he] at hr
    rw [← ENNReal.ofReal_div_of_pos hm] at hr
    exact hr
  have hc : Real.HolderConjugate (p / (p - 1)) p :=
    (Real.HolderConjugate.conjExponent hp).symm
  let : ENNReal.HolderConjugate
      (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) :=
    hc.ennrealOfReal
  have hprod : Integrable (fun x => b x ^ (p - 1) * |h x|) mu := by
    convert! hbp.integrable_mul hh.norm using 1
  let bound : X → ℝ := fun x => p * b x ^ (p - 1) * |h x|
  have hbound_int : Integrable bound mu := by
    simpa only [bound, mul_assoc] using hprod.const_mul p
  let F : ℝ → X → ℝ := fun t x => |f x + t * h x| ^ p
  let F' : ℝ → X → ℝ :=
    fun t x => (p * |f x + t * h x| ^ (p - 2) *
      (f x + t * h x)) * h x
  have hF_meas (t : ℝ) : AEStronglyMeasurable (F t) mu := by
    exact ((hf.aestronglyMeasurable.add
      (hh.aestronglyMeasurable.const_mul t)).norm.aemeasurable.pow_const p
      ).aestronglyMeasurable
  have hF_int : Integrable (F 0) mu := by
    have hi := hf.integrable_norm_rpow
      (by positivity : ENNReal.ofReal p ≠ 0) ENNReal.ofReal_ne_top
    simpa only [F, zero_mul, add_zero, Real.norm_eq_abs,
      ENNReal.toReal_ofReal (le_of_lt hp0)] using hi
  have hF'_meas : AEStronglyMeasurable (F' 0) mu := by
    have ha :
        AEStronglyMeasurable (fun x => |f x| ^ (p - 2)) mu :=
      (hf.aestronglyMeasurable.norm.aemeasurable.pow_const
        (p - 2)).aestronglyMeasurable
    convert! ((ha.const_mul p).mul hf.aestronglyMeasurable).mul
      hh.aestronglyMeasurable using 1
    all_goals
      funext x
      simp only [F', zero_mul, add_zero, Pi.mul_apply]
  have hbound :
      ∀ᵐ x ∂mu, ∀ t ∈ ball (0 : ℝ) 1, ‖F' t x‖ ≤ bound x := by
    apply Filter.Eventually.of_forall
    intro x t ht
    have ht1 : |t| < 1 := by
      simpa only [mem_ball, Real.dist_eq, sub_zero] using ht
    have hu : |f x + t * h x| ≤ b x := by
      calc
        |f x + t * h x| ≤ |f x| + |t * h x| := abs_add_le _ _
        _ = |f x| + |t| * |h x| := by rw [abs_mul]
        _ ≤ |f x| + 1 * |h x| :=
          add_le_add le_rfl
            (mul_le_mul_of_nonneg_right (le_of_lt ht1) (abs_nonneg _))
        _ = b x := by simp only [one_mul, b]
    change
      ‖(p * |f x + t * h x| ^ (p - 2) *
        (f x + t * h x)) * h x‖ ≤
        p * b x ^ (p - 1) * |h x|
    rw [Real.norm_eq_abs, abs_line_coefficient hp]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hu (le_of_lt hm))
        (le_of_lt hp0)) (abs_nonneg _)
  have hdiff :
      ∀ᵐ x ∂mu, ∀ t ∈ ball (0 : ℝ) 1,
        HasDerivAt (fun s => F s x) (F' t x) t := by
    apply Filter.Eventually.of_forall
    intro x t _
    have hl : HasDerivAt (fun s : ℝ => f x + s * h x) (h x) t := by
      convert! (hasDerivAt_const t (f x)).add
        ((hasDerivAt_id t).mul_const (h x)) using 1
      ring
    exact (hasDerivAt_abs_rpow (f x + t * h x) hp).comp t hl
  have hresult :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1))
      (Filter.Eventually.of_forall hF_meas)
      hF_int hF'_meas hbound hbound_int hdiff
  simpa only [F, F', zero_mul, add_zero] using hresult

end PlanarPDE.LeastEnergy
