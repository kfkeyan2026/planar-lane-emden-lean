import LargeRatioCorrectorTailIntegrals

set_option autoImplicit false
set_option maxHeartbeats 10000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace RadialShooting.LargeRatioCorrector

theorem integral_error_from_logarithmic_tail
    {f g : ℝ → ℝ} {A B C : ℝ}
    (_hA : 0 ≤ A) (_hB : 0 ≤ B) (_hC : 0 ≤ C)
    (hf : IntegrableOn f (Ioi 0))
    (hg : IntegrableOn g (Ioi 1))
    (hnear : ∀ r ∈ Ioc (0 : ℝ) 1, |f r| ≤ A)
    (htail : ∀ r > 1,
      |f r - g r| ≤
        B * r ^ (-3 : ℝ) + C * (Real.log r * r ^ (-3 : ℝ))) :
    |(∫ r in Ioi (0 : ℝ), f r) -
        (∫ r in Ioi (1 : ℝ), g r)| ≤
      A + B / 2 + C / 4 := by
  have hf₁ : IntegrableOn f (Ioi (1 : ℝ)) :=
    hf.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))

  have hnearIntegral : |∫ r in (0 : ℝ)..1, f r| ≤ A := by
    have h :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 1) (C := A) (f := f)
        (by
          intro r hr
          rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
          simpa only [Real.norm_eq_abs] using hnear r hr)
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using h

  obtain ⟨hp, hl, hpIntegral, hlIntegral⟩ :=
    power_log_tail_moments (m := (2 : ℝ)) (by norm_num)

  have hp' :
      IntegrableOn (fun r : ℝ => r ^ (-3 : ℝ)) (Ioi 1) := by
    convert hp using 1
    norm_num

  have hl' :
      IntegrableOn
        (fun r : ℝ => Real.log r * r ^ (-3 : ℝ)) (Ioi 1) := by
    convert hl using 1
    norm_num

  have hpIntegral' :
      (∫ r in Ioi (1 : ℝ), r ^ (-3 : ℝ)) = 1 / 2 := by
    convert hpIntegral using 1
    norm_num

  have hlIntegral' :
      (∫ r in Ioi (1 : ℝ), Real.log r * r ^ (-3 : ℝ)) =
        1 / 4 := by
    convert hlIntegral using 1 <;> norm_num

  have hmajorant :
      IntegrableOn
        (fun r : ℝ =>
          B * r ^ (-3 : ℝ) +
            C * (Real.log r * r ^ (-3 : ℝ)))
        (Ioi 1) :=
    (hp'.const_mul B).add (hl'.const_mul C)

  have hmajorantIntegral :
      (∫ r in Ioi (1 : ℝ),
        B * r ^ (-3 : ℝ) +
          C * (Real.log r * r ^ (-3 : ℝ))) =
        B / 2 + C / 4 := by
    rw [integral_add (hp'.const_mul B) (hl'.const_mul C),
      integral_const_mul, integral_const_mul,
      hpIntegral', hlIntegral']
    ring

  have hdiff : IntegrableOn (fun r => f r - g r) (Ioi (1 : ℝ)) :=
    hf₁.sub hg

  have htailIntegral :
      |∫ r in Ioi (1 : ℝ), f r - g r| ≤ B / 2 + C / 4 := by
    calc
      |∫ r in Ioi (1 : ℝ), f r - g r|
          ≤ ∫ r in Ioi (1 : ℝ), |f r - g r| :=
        abs_integral_le_integral_abs
      _ ≤ ∫ r in Ioi (1 : ℝ),
          B * r ^ (-3 : ℝ) +
            C * (Real.log r * r ^ (-3 : ℝ)) := by
        apply integral_mono_ae hdiff.abs hmajorant
        exact ae_restrict_of_forall_mem measurableSet_Ioi
          (fun r hr => htail r hr)
      _ = B / 2 + C / 4 := hmajorantIntegral

  have hsplit :
      (∫ r in Ioi (0 : ℝ), f r) -
          (∫ r in Ioi (1 : ℝ), g r) =
        (∫ r in (0 : ℝ)..1, f r) +
          (∫ r in Ioi (1 : ℝ), f r - g r) := by
    rw [integral_sub hf₁ hg,
      ← intervalIntegral.integral_interval_add_Ioi hf hf₁]
    ring

  rw [hsplit]
  calc
    |(∫ r in (0 : ℝ)..1, f r) +
        (∫ r in Ioi (1 : ℝ), f r - g r)|
        ≤ |∫ r in (0 : ℝ)..1, f r| +
          |∫ r in Ioi (1 : ℝ), f r - g r| :=
      abs_add_le _ _
    _ ≤ A + (B / 2 + C / 4) :=
      add_le_add hnearIntegral htailIntegral
    _ = A + B / 2 + C / 4 := by ring

end RadialShooting.LargeRatioCorrector
