import ProjectionDifferenceCalculus
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RadialPower.ProjectionBoundaryRegularity

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def normalSecondFormula (a b g XX V XY : Plane → ℝ) : Plane → ℝ :=
  fun x => (-g x - XX x + b x * V x + 2 * a x * XY x) /
    (1 + (a x)^2)

theorem normalSecondFormula_denominator_ge_one
    (a : Plane → ℝ) (x : Plane) :
    1 ≤ 1 + (a x)^2 := by
  nlinarith [sq_nonneg (a x)]

theorem normalSecondFormula_reciprocal_bounds
    (a : Plane → ℝ) (x : Plane) :
    0 ≤ (1 + (a x)^2)⁻¹ ∧ (1 + (a x)^2)⁻¹ ≤ 1 := by
  have hd := normalSecondFormula_denominator_ge_one a x
  have hp : 0 < 1 + (a x)^2 := by linarith
  constructor
  · exact inv_nonneg.mpr hp.le
  · apply (inv_le_one₀ hp).mpr
    exact hd

theorem normalSecondFormula_abs_le
    {a b g XX V XY : Plane → ℝ} {K L : ℝ}
    (_hK : 0 ≤ K) (_hL : 0 ≤ L) (x : Plane)
    (ha : |a x| ≤ K) (hb : |b x| ≤ L) :
    |normalSecondFormula a b g XX V XY x| ≤
      |g x| + |XX x| + L * |V x| + 2 * K * |XY x| := by
  have hd : 1 ≤ 1 + (a x)^2 :=
    normalSecondFormula_denominator_ge_one a x
  have hp : 0 < 1 + (a x)^2 := by linarith
  have hn :
      |-g x - XX x + b x * V x + 2 * a x * XY x| ≤
        |g x| + |XX x| + L * |V x| + 2 * K * |XY x| := by
    have h₁ := abs_add_le (-g x - XX x) (b x * V x)
    have h₂ := abs_add_le (-g x - XX x + b x * V x)
      (2 * a x * XY x)
    have h₃ := abs_sub (-g x) (XX x)
    have h₄ : |b x| * |V x| ≤ L * |V x| :=
      mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    have h₅ : 2 * |a x| * |XY x| ≤ 2 * K * |XY x| := by
      nlinarith [abs_nonneg (XY x)]
    simp only [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      at h₁ h₂ h₃
    linarith
  unfold normalSecondFormula
  rw [abs_div, abs_of_pos hp]
  exact le_trans
    ((div_le_iff₀ hp).mpr
      (le_mul_of_one_le_right (abs_nonneg _) hd))
    hn

theorem l2Size_add_le
    {Ω : Set Plane} {f g : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω)) :
    l2Size Ω (fun x => f x + g x) ≤ l2Size Ω f + l2Size Ω g := by
  have hf_fin : eLpNorm f 2 (volume.restrict Ω) ≠ ⊤ :=
    ne_top_of_lt hf.eLpNorm_lt_top
  have hg_fin : eLpNorm g 2 (volume.restrict Ω) ≠ ⊤ :=
    ne_top_of_lt hg.eLpNorm_lt_top
  have hsum_fin :
      eLpNorm f 2 (volume.restrict Ω) +
        eLpNorm g 2 (volume.restrict Ω) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hf_fin, hg_fin⟩
  have h := ENNReal.toReal_mono hsum_fin
    (eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  rw [ENNReal.toReal_add hf_fin hg_fin] at h
  exact h

theorem continuous_multiplier_memLp_l2Size_le
    {Ω : Set Plane} {c f : Plane → ℝ} {C : ℝ}
    (hc : Continuous c) (hC : 0 ≤ C)
    (hbound : ∀ x, |c x| ≤ C)
    (hf : MemLp f 2 (volume.restrict Ω)) :
    MemLp (fun x => c x * f x) 2 (volume.restrict Ω) ∧
      l2Size Ω (fun x => c x * f x) ≤ C * l2Size Ω f := by
  have hmeas :
      AEStronglyMeasurable (fun x => c x * f x) (volume.restrict Ω) :=
    hc.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hdom : ∀ x, ‖c x * f x‖ ≤ ‖C • f x‖ := by
    intro x
    simp only [norm_mul, Real.norm_eq_abs, smul_eq_mul,
      abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hbound x) (abs_nonneg _)
  have hmem : MemLp (fun x => c x * f x) 2 (volume.restrict Ω) :=
    (hf.const_smul C).of_le hmeas (Filter.Eventually.of_forall hdom)
  refine ⟨hmem, l2Size_le_mul hmem hf ?_⟩
  exact Filter.Eventually.of_forall (fun x => by
    simpa only [norm_mul, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_right (hbound x) (abs_nonneg (f x)))

theorem normalSecondFormula_memLp_l2Size_le
    {Ω : Set Plane} {a b g XX V XY : Plane → ℝ} {K L : ℝ}
    (ha : Continuous a) (hb : Continuous b)
    (hK : 0 ≤ K) (hL : 0 ≤ L)
    (ha_bound : ∀ x, |a x| ≤ K)
    (hb_bound : ∀ x, |b x| ≤ L)
    (hg : MemLp g 2 (volume.restrict Ω))
    (hXX : MemLp XX 2 (volume.restrict Ω))
    (hV : MemLp V 2 (volume.restrict Ω))
    (hXY : MemLp XY 2 (volume.restrict Ω)) :
    MemLp (normalSecondFormula a b g XX V XY) 2 (volume.restrict Ω) ∧
      l2Size Ω (normalSecondFormula a b g XX V XY) ≤
        l2Size Ω g + l2Size Ω XX +
          L * l2Size Ω V + 2 * K * l2Size Ω XY := by
  let r : Plane → ℝ := fun x => 1 / (1 + (a x)^2)
  have hr : Continuous r := by
    exact continuous_const.div (continuous_const.add (ha.pow 2))
      (fun x => by positivity)
  have hr_bound : ∀ x, |r x| ≤ 1 := by
    intro x
    have hx := normalSecondFormula_reciprocal_bounds a x
    simpa only [r, one_div, abs_of_nonneg hx.1] using hx.2
  have hbV := continuous_multiplier_memLp_l2Size_le
    hb hL hb_bound hV
  have haXY := continuous_multiplier_memLp_l2Size_le
    ha hK ha_bound hXY
  have hnum :
      MemLp
        (fun x => -g x - XX x + b x * V x + 2 * a x * XY x)
        2 (volume.restrict Ω) := by
    convert ((hg.neg.sub hXX).add hbV.1).add
      (haXY.1.const_smul (2 : ℝ)) using 1
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hYY :
      MemLp (normalSecondFormula a b g XX V XY) 2
        (volume.restrict Ω) := by
    have hm := (continuous_multiplier_memLp_l2Size_le
      hr (by norm_num : (0 : ℝ) ≤ 1) hr_bound hnum).1
    convert hm using 1
    funext x
    simp only [normalSecondFormula, r, div_eq_mul_inv, one_mul]
    ring
  let H : Plane → ℝ :=
    fun x => ‖g x‖ + ‖XX x‖ + L * ‖V x‖ + (2 * K) * ‖XY x‖
  have hgN : MemLp (fun x => ‖g x‖) 2 (volume.restrict Ω) := hg.norm
  have hXXN : MemLp (fun x => ‖XX x‖) 2 (volume.restrict Ω) := hXX.norm
  have hVN : MemLp (fun x => ‖V x‖) 2 (volume.restrict Ω) := hV.norm
  have hXYN : MemLp (fun x => ‖XY x‖) 2 (volume.restrict Ω) := hXY.norm
  have hLV := continuous_multiplier_memLp_l2Size_le
    (continuous_const : Continuous (fun _ : Plane => L))
    hL (fun _ => by rw [abs_of_nonneg hL]) hVN
  have h2K : 0 ≤ 2 * K := mul_nonneg (by norm_num) hK
  have hKXY := continuous_multiplier_memLp_l2Size_le
    (continuous_const : Continuous (fun _ : Plane => 2 * K))
    h2K (fun _ => by rw [abs_of_nonneg h2K]) hXYN
  have hH : MemLp H 2 (volume.restrict Ω) :=
    ((hgN.add hXXN).add hLV.1).add hKXY.1
  have hH_nonneg : ∀ x, 0 ≤ H x := by
    intro x
    dsimp [H]
    positivity
  have hcompare :
      l2Size Ω (normalSecondFormula a b g XX V XY) ≤ l2Size Ω H := by
    have hh := l2Size_le_mul hYY hH (C := 1)
      (Filter.Eventually.of_forall (fun x => by
        change |normalSecondFormula a b g XX V XY x| ≤ 1 * |H x|
        rw [one_mul, abs_of_nonneg (hH_nonneg x)]
        simpa only [H, Real.norm_eq_abs] using
          normalSecondFormula_abs_le
            (g := g) (XX := XX) (V := V) (XY := XY)
            hK hL x (ha_bound x) (hb_bound x)))
    simpa only [one_mul] using hh
  have hsum :
      l2Size Ω H ≤
        l2Size Ω (fun x => ‖g x‖) +
          l2Size Ω (fun x => ‖XX x‖) +
          L * l2Size Ω (fun x => ‖V x‖) +
          (2 * K) * l2Size Ω (fun x => ‖XY x‖) := by
    have h₁ := l2Size_add_le hgN hXXN
    have h₂ := l2Size_add_le (hgN.add hXXN) hLV.1
    have h₃ := l2Size_add_le ((hgN.add hXXN).add hLV.1) hKXY.1
    change
      l2Size Ω (fun x => ‖g x‖ + ‖XX x‖ + L * ‖V x‖) ≤
        l2Size Ω (fun x => ‖g x‖ + ‖XX x‖) +
          l2Size Ω (fun x => L * ‖V x‖) at h₂
    change
      l2Size Ω H ≤
        l2Size Ω (fun x => ‖g x‖ + ‖XX x‖ + L * ‖V x‖) +
          l2Size Ω (fun x => 2 * K * ‖XY x‖) at h₃
    linarith [hLV.2, hKXY.2]
  have hg_eq : l2Size Ω (fun x => ‖g x‖) = l2Size Ω g := by
    simp only [l2Size, eLpNorm_norm]
  have hXX_eq : l2Size Ω (fun x => ‖XX x‖) = l2Size Ω XX := by
    simp only [l2Size, eLpNorm_norm]
  have hV_eq : l2Size Ω (fun x => ‖V x‖) = l2Size Ω V := by
    simp only [l2Size, eLpNorm_norm]
  have hXY_eq : l2Size Ω (fun x => ‖XY x‖) = l2Size Ω XY := by
    simp only [l2Size, eLpNorm_norm]
  rw [hg_eq, hXX_eq, hV_eq, hXY_eq] at hsum
  exact ⟨hYY, hcompare.trans hsum⟩

end RadialPower.ProjectionBoundaryRegularity

#print axioms RadialPower.ProjectionBoundaryRegularity.normalSecondFormula_denominator_ge_one
#print axioms RadialPower.ProjectionBoundaryRegularity.normalSecondFormula_reciprocal_bounds
#print axioms RadialPower.ProjectionBoundaryRegularity.normalSecondFormula_abs_le
#print axioms RadialPower.ProjectionBoundaryRegularity.l2Size_add_le
#print axioms RadialPower.ProjectionBoundaryRegularity.continuous_multiplier_memLp_l2Size_le
#print axioms RadialPower.ProjectionBoundaryRegularity.normalSecondFormula_memLp_l2Size_le
