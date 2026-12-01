import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 10000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace RadialShooting.LargeRatioCorrector

theorem volterra_source_bounds
    {T M B H dX dY : ℝ}
    (hT : 0 ≤ T) (hM : 0 ≤ M) (_hB : 0 ≤ B) (hH : 0 ≤ H)
    {X Y F G : ℝ → ℝ}
    (hXc : ContinuousOn X (Ici T)) (hYc : ContinuousOn Y (Ici T))
    (hFc : ContinuousOn F (Ici T)) (hGc : ContinuousOn G (Ici T))
    (hinitX : |X T| + |dX| ≤ M)
    (hinitY : |Y T| + |dY| ≤ M)
    (hX : ∀ t ≥ T,
      X t = X T + (t - T) * dX + (∫ s in T..t, (t - s) * F s))
    (hY : ∀ t ≥ T,
      Y t = Y T + (t - T) * dY + (∫ s in T..t, (t - s) * G s))
    (hF : ∀ s ≥ T, |F s| ≤ B * |Y s| + H * (1 + s) ^ 2)
    (hG : ∀ s ≥ T,
      |G s| ≤ B * Real.exp (-2 * s) * |X s| + H * Real.exp (-s)) :
    ∀ t ≥ T,
      |X t| ≤
          (M + H) * (1 + t) ^ 4 +
            B * (∫ s in Icc T t, (t - s) * |Y s|) ∧
      |Y t| ≤
          (M + H) * (1 + t) +
            B * (∫ s in Icc T t, (t - s) * Real.exp (-2 * s) * |X s|) := by
  intro t htt
  have ht : 0 ≤ t := le_trans hT htt
  have hL : 1 ≤ 1 + t := by linarith
  have hL0 : 0 ≤ 1 + t := by linarith
  have hdt : 0 ≤ t - T := sub_nonneg.mpr htt
  have hdtL : t - T ≤ 1 + t := by linarith
  have hsub : Icc T t ⊆ Ici T := fun _ hs => hs.1
  have hkernel : ContinuousOn (fun s : ℝ => t - s) (Icc T t) :=
    continuous_const.continuousOn.sub continuous_id.continuousOn
  have hXi : ContinuousOn X (Icc T t) := hXc.mono hsub
  have hYi : ContinuousOn Y (Icc T t) := hYc.mono hsub
  have hFi : ContinuousOn F (Icc T t) := hFc.mono hsub
  have hGi : ContinuousOn G (Icc T t) := hGc.mono hsub
  have hpoly : Continuous (fun s : ℝ => (1 + s) ^ 2) := by
    fun_prop
  have he : Continuous (fun s : ℝ => Real.exp (-s)) := by
    fun_prop
  have he₂ : Continuous (fun s : ℝ => Real.exp (-2 * s)) := by
    fun_prop
  have iF : IntegrableOn (fun s => (t - s) * F s) (Icc T t) :=
    (hkernel.mul hFi).integrableOn_Icc (μ := volume)
  have iG : IntegrableOn (fun s => (t - s) * G s) (Icc T t) :=
    (hkernel.mul hGi).integrableOn_Icc (μ := volume)
  have iaF : IntegrableOn (fun s => (t - s) * |F s|) (Icc T t) :=
    (hkernel.mul hFi.abs).integrableOn_Icc (μ := volume)
  have iaG : IntegrableOn (fun s => (t - s) * |G s|) (Icc T t) :=
    (hkernel.mul hGi.abs).integrableOn_Icc (μ := volume)
  have iCY : IntegrableOn (fun s => (t - s) * |Y s|) (Icc T t) :=
    (hkernel.mul hYi.abs).integrableOn_Icc (μ := volume)
  have iCX :
      IntegrableOn
        (fun s => (t - s) * Real.exp (-2 * s) * |X s|) (Icc T t) :=
    ((hkernel.mul he₂.continuousOn).mul hXi.abs).integrableOn_Icc
      (μ := volume)
  have iP :
      IntegrableOn (fun s => (t - s) * (1 + s) ^ 2) (Icc T t) :=
    (hkernel.mul hpoly.continuousOn).integrableOn_Icc (μ := volume)
  have iE :
      IntegrableOn (fun s => (t - s) * Real.exp (-s)) (Icc T t) :=
    (hkernel.mul he.continuousOn).integrableOn_Icc (μ := volume)
  have iExp : IntegrableOn (fun s => Real.exp (-s)) (Icc T t) :=
    he.continuousOn.integrableOn_Icc (μ := volume) (a := T) (b := t)
  have convert_interval (f : ℝ → ℝ) :
      (∫ s in T..t, f s) = (∫ s in Icc T t, f s) := by
    rw [intervalIntegral.integral_of_le htt, integral_Icc_eq_integral_Ioc]
  have abs_source (K : ℝ → ℝ)
      (_hi : IntegrableOn (fun s => (t - s) * K s) (Icc T t)) :
      |(∫ s in Icc T t, (t - s) * K s)| ≤
        (∫ s in Icc T t, (t - s) * |K s|) := by
    calc
      |(∫ s in Icc T t, (t - s) * K s)| ≤
          (∫ s in Icc T t, |(t - s) * K s|) := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm
            (f := fun s : ℝ => (t - s) * K s)
            (μ := volume.restrict (Icc T t)))
      _ = (∫ s in Icc T t, (t - s) * |K s|) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro s hs
        dsimp only
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
  have initial (a b : ℝ) (hab : |a| + |b| ≤ M) :
      |a + (t - T) * b| ≤ M * (1 + t) := by
    calc
      |a + (t - T) * b| ≤ |a| + |(t - T) * b| := abs_add_le _ _
      _ = |a| + (t - T) * |b| := by
        rw [abs_mul, abs_of_nonneg hdt]
      _ ≤ (|a| + |b|) * (1 + t) := by
        nlinarith [abs_nonneg a, abs_nonneg b]
      _ ≤ M * (1 + t) := mul_le_mul_of_nonneg_right hab hL0
  have sourceF :
      (∫ s in Icc T t, (t - s) * |F s|) ≤
        B * (∫ s in Icc T t, (t - s) * |Y s|) +
          H * (∫ s in Icc T t, (t - s) * (1 + s) ^ 2) := by
    calc
      _ ≤ (∫ s in Icc T t,
          B * ((t - s) * |Y s|) + H * ((t - s) * (1 + s) ^ 2)) := by
        apply integral_mono_ae iaF
          ((iCY.const_mul B).add (iP.const_mul H))
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hh := mul_le_mul_of_nonneg_left (hF s hs.1)
          (sub_nonneg.mpr hs.2)
        simp only [Pi.add_apply]
        nlinarith
      _ = _ := by
        rw [integral_add (iCY.const_mul B) (iP.const_mul H),
          integral_const_mul, integral_const_mul]
  have sourceG :
      (∫ s in Icc T t, (t - s) * |G s|) ≤
        B * (∫ s in Icc T t, (t - s) * Real.exp (-2 * s) * |X s|) +
          H * (∫ s in Icc T t, (t - s) * Real.exp (-s)) := by
    calc
      _ ≤ (∫ s in Icc T t,
          B * ((t - s) * Real.exp (-2 * s) * |X s|) +
            H * ((t - s) * Real.exp (-s))) := by
        apply integral_mono_ae iaG
          ((iCX.const_mul B).add (iE.const_mul H))
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hh := mul_le_mul_of_nonneg_left (hG s hs.1)
          (sub_nonneg.mpr hs.2)
        simp only [Pi.add_apply]
        nlinarith
      _ = _ := by
        rw [integral_add (iCX.const_mul B) (iE.const_mul H),
          integral_const_mul, integral_const_mul]
  have poly_bound :
      (∫ s in Icc T t, (t - s) * (1 + s) ^ 2) ≤ (1 + t) ^ 4 := by
    have hp :
        (∫ s in Icc T t, (t - s) * (1 + s) ^ 2) ≤
          (t - T) * (1 + t) ^ 3 := by
      calc
        _ ≤ (∫ _s in Icc T t, (1 + t) ^ 3) := by
          apply integral_mono_ae iP
            ((continuousOn_const :
              ContinuousOn (fun _ : ℝ => (1 + t) ^ 3) (Icc T t)).integrableOn_Icc
                (μ := volume))
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          have hs0 : 0 ≤ 1 + s := by
            linarith [hs.1]
          have hst : 1 + s ≤ 1 + t := by
            linarith [hs.2]
          have hk : t - s ≤ 1 + t := by
            linarith [hs.1]
          have hsq : (1 + s) ^ 2 ≤ (1 + t) ^ 2 :=
            pow_le_pow_left₀ hs0 hst 2
          calc
            (t - s) * (1 + s) ^ 2 ≤
                (1 + t) * (1 + t) ^ 2 :=
              mul_le_mul hk hsq (sq_nonneg _) hL0
            _ = (1 + t) ^ 3 := by ring
        _ = (t - T) * (1 + t) ^ 3 := by
          simp [hdt]
    calc
      _ ≤ (t - T) * (1 + t) ^ 3 := hp
      _ ≤ (1 + t) * (1 + t) ^ 3 :=
        mul_le_mul_of_nonneg_right hdtL (pow_nonneg hL0 3)
      _ = (1 + t) ^ 4 := by ring
  have exp_integral :
      (∫ s in Icc T t, Real.exp (-s)) =
        Real.exp (-T) - Real.exp (-t) := by
    rw [← convert_interval]
    have hd : ∀ s ∈ uIcc T t,
        HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-s)) s := by
      intro s _
      convert! ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).neg
        using 1 ; ring
    convert intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (he.intervalIntegrable T t) using 1 ; ring
  have exp_bound :
      (∫ s in Icc T t, (t - s) * Real.exp (-s)) ≤ 1 + t := by
    have hexp_le : Real.exp (-T) ≤ 1 := by
      simpa using Real.exp_le_exp.mpr (show -T ≤ 0 by linarith)
    calc
      _ ≤ (∫ s in Icc T t, (1 + t) * Real.exp (-s)) := by
        apply integral_mono_ae iE (iExp.const_mul (1 + t))
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        linarith [hs.1]
      _ = (1 + t) * (Real.exp (-T) - Real.exp (-t)) := by
        rw [integral_const_mul, exp_integral]
      _ ≤ (1 + t) * 1 := by
        apply mul_le_mul_of_nonneg_left _ hL0
        linarith [Real.exp_pos (-t)]
      _ = 1 + t := mul_one _
  have hpower : 1 + t ≤ (1 + t) ^ 4 := by
    have h₂ : 1 ≤ (1 + t) ^ 2 := by
      nlinarith
    nlinarith [sq_nonneg ((1 + t) ^ 2 - (1 + t))]
  constructor
  · calc
      |X t| ≤ |X T + (t - T) * dX| +
          |(∫ s in Icc T t, (t - s) * F s)| := by
        rw [hX t htt, convert_interval]
        exact abs_add_le _ _
      _ ≤ M * (1 + t) + (∫ s in Icc T t, (t - s) * |F s|) :=
        add_le_add (initial _ _ hinitX) (abs_source F iF)
      _ ≤ M * (1 + t) +
          (B * (∫ s in Icc T t, (t - s) * |Y s|) +
            H * (∫ s in Icc T t, (t - s) * (1 + s) ^ 2)) :=
        add_le_add le_rfl sourceF
      _ ≤ (M + H) * (1 + t) ^ 4 +
          B * (∫ s in Icc T t, (t - s) * |Y s|) := by
        have hm := mul_le_mul_of_nonneg_left hpower hM
        have hh := mul_le_mul_of_nonneg_left poly_bound hH
        nlinarith
  · calc
      |Y t| ≤ |Y T + (t - T) * dY| +
          |(∫ s in Icc T t, (t - s) * G s)| := by
        rw [hY t htt, convert_interval]
        exact abs_add_le _ _
      _ ≤ M * (1 + t) + (∫ s in Icc T t, (t - s) * |G s|) :=
        add_le_add (initial _ _ hinitY) (abs_source G iG)
      _ ≤ M * (1 + t) +
          (B * (∫ s in Icc T t, (t - s) * Real.exp (-2 * s) * |X s|) +
            H * (∫ s in Icc T t, (t - s) * Real.exp (-s))) :=
        add_le_add le_rfl sourceG
      _ ≤ (M + H) * (1 + t) +
          B * (∫ s in Icc T t, (t - s) * Real.exp (-2 * s) * |X s|) := by
        have hh := mul_le_mul_of_nonneg_left exp_bound hH
        nlinarith

end RadialShooting.LargeRatioCorrector
