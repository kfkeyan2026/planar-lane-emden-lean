import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace PlanarPDE.LeastEnergy

theorem exists_lp_norming_function
    {X : Type*} [MeasurableSpace X] (mu : Measure X)
    {p q : Real} (hpq : p.HolderConjugate q)
    [Fact (1 <= ENNReal.ofReal p)] [Fact (1 <= ENNReal.ofReal q)]
    (f : Lp Real (ENNReal.ofReal p) mu) (hf : f ≠ 0) :
    exists g : Lp Real (ENNReal.ofReal q) mu,
      norm g = 1 /\ (∫ x, f x * g x ∂mu) = norm f := by
  have hp : 0 < p := hpq.pos
  have hq : 0 < q := hpq.symm.pos
  let h : ℝ := p - 1
  have hh : 0 < h := sub_pos.mpr hpq.lt
  have hqh : q * h = p := by
    have hi := hpq.inv_add_inv_eq_one
    field_simp at hi
    dsimp [h]
    nlinarith
  have hdiv : p / h = q := by
    apply (div_eq_iff (ne_of_gt hh)).2
    nlinarith [hqh]
  have hexp :
      ENNReal.ofReal p / ENNReal.ofReal h = ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_div_of_pos hh, hdiv]
  have hb : MemLp (fun x => ‖f x‖ ^ h) (ENNReal.ofReal q) mu := by
    have ht := (Lp.memLp f).norm_rpow_div (ENNReal.ofReal h)
    simpa only [ENNReal.toReal_ofReal hh.le, hexp] using ht
  let v : X → ℝ := fun x =>
    if 0 ≤ f x then |f x| ^ h else -(|f x| ^ h)
  have hvnorm : ∀ x, ‖v x‖ = ‖f x‖ ^ h := by
    intro x
    change |if 0 ≤ f x then |f x| ^ h else -(|f x| ^ h)| =
      |f x| ^ h
    split_ifs
    · exact abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [abs_neg]
      exact abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
  have hvmeas : AEStronglyMeasurable v mu := by
    have hs : MeasurableSet {x : X | 0 ≤ f x} :=
      measurableSet_le measurable_const (Lp.stronglyMeasurable f).measurable
    have hpiece := AEStronglyMeasurable.piecewise hs
      (hb.1.mono_measure Measure.restrict_le_self)
      (hb.1.neg.mono_measure Measure.restrict_le_self)
    convert hpiece using 1
    funext x
    by_cases hx : 0 ≤ f x <;>
      simp [v, Set.piecewise, hx, Real.norm_eq_abs]
  have hemul :
      ENNReal.ofReal q * ENNReal.ofReal h = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul hq.le, hqh]
  have hev :
      eLpNorm v (ENNReal.ofReal q) mu =
        (eLpNorm f (ENNReal.ofReal p) mu) ^ h := by
    calc
      eLpNorm v (ENNReal.ofReal q) mu =
          eLpNorm (fun x => ‖f x‖ ^ h) (ENNReal.ofReal q) mu := by
        apply eLpNorm_congr_norm_ae
        exact Filter.Eventually.of_forall fun x => by
          rw [hvnorm x,
            Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      _ = (eLpNorm f (ENNReal.ofReal p) mu) ^ h := by
        rw [eLpNorm_norm_rpow f hh, hemul]
  have hv : MemLp v (ENNReal.ofReal q) mu := by
    refine ⟨hvmeas, ?_⟩
    rw [hev]
    exact ENNReal.rpow_lt_top_of_nonneg hh.le (Lp.memLp f).2.ne
  let w : Lp ℝ (ENNReal.ofReal q) mu := hv.toLp v
  have hw : ‖w‖ = ‖f‖ ^ h := by
    rw [show w = hv.toLp v from rfl, Lp.norm_toLp, hev,
      ← ENNReal.toReal_rpow, ← Lp.norm_def]
  have hvprod : ∀ x, f x * v x = ‖f x‖ ^ p := by
    intro x
    by_cases hx : f x = 0
    · simp [v, hx, Real.zero_rpow (ne_of_gt hh),
        Real.zero_rpow (ne_of_gt hp)]
    · have ha : 0 < |f x| := abs_pos.mpr hx
      have he : f x * v x = |f x| * |f x| ^ h := by
        dsimp [v]
        split_ifs with hs
        · rw [abs_of_nonneg hs]
        · rw [abs_of_neg (lt_of_not_ge hs)]
          ring
      rw [he, Real.norm_eq_abs]
      calc
        |f x| * |f x| ^ h = |f x| ^ (1 + h) := by
          rw [Real.rpow_add ha, Real.rpow_one]
        _ = |f x| ^ p := by
          congr 1
          dsimp [h]
          ring
  let I : ℝ := ∫ x, ‖f x‖ ^ p ∂mu
  have hI : 0 ≤ I := by
    apply integral_nonneg
    intro x
    exact Real.rpow_nonneg (norm_nonneg _) _
  have hnI : ‖f‖ = I ^ (1 / p) := by
    rw [Lp.norm_def,
      (Lp.memLp f).eLpNorm_eq_integral_rpow_norm
        (by positivity : ENNReal.ofReal p ≠ 0) ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_ofReal hp.le]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hI _)]
    simp only [one_div, I]
  have hIp : I = ‖f‖ ^ p := by
    rw [hnI, ← Real.rpow_mul hI]
    simp [ne_of_gt hp]
  let : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
    hpq.ennrealOfReal
  have hprod : Integrable (fun x => f x * v x) mu :=
    (Lp.memLp f).integrable_mul hv
  have hwprod : (∫ x, f x * w x ∂mu) = ‖f‖ ^ p := by
    calc
      (∫ x, f x * w x ∂mu) = ∫ x, f x * v x ∂mu := by
        apply integral_congr_ae
        filter_upwards [hv.coeFn_toLp] with x hx
        simp only [w, hx]
      _ = I := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hvprod
      _ = ‖f‖ ^ p := hIp
  have hn : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hd : 0 < ‖f‖ ^ h := Real.rpow_pos_of_pos hn _
  let g : Lp ℝ (ENNReal.ofReal q) mu := (‖f‖ ^ h)⁻¹ • w
  refine ⟨g, ?_, ?_⟩
  · dsimp [g]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), hw]
    exact inv_mul_cancel₀ (ne_of_gt hd)
  · calc
      (∫ x, f x * g x ∂mu) =
          ∫ x, (‖f‖ ^ h)⁻¹ * (f x * w x) ∂mu := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul (‖f‖ ^ h)⁻¹ w] with x hx
        dsimp [g]
        rw [hx]
        change f x * ((‖f‖ ^ h)⁻¹ * w x) =
          (‖f‖ ^ h)⁻¹ * (f x * w x)
        ring
      _ = (‖f‖ ^ h)⁻¹ * ‖f‖ ^ p := by
        rw [integral_const_mul, hwprod]
      _ = ‖f‖ := by
        have he : p = h + 1 := by
          dsimp [h]
          ring
        have hpow : ‖f‖ ^ p = ‖f‖ ^ h * ‖f‖ :=
          (congrArg (fun a : ℝ => ‖f‖ ^ a) he).trans (by
            rw [Real.rpow_add hn, Real.rpow_one])
        rw [hpow, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hd), one_mul]

end PlanarPDE.LeastEnergy
