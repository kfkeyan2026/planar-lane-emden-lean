import LinearPhysicalDiskGreen

set_option autoImplicit false

noncomputable section

open Set MeasureTheory

namespace RadialPower.ProjectedLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem physical_boundary_pair_estimate {ξ : Plane} {R b D : ℝ}
    (hR : 0 ≤ R) (hb : 0 ≤ b) (hD : 0 ≤ D)
    {u v Su Sv : Plane → ℝ}
    (hval : ∀ θ : ℝ, |u (physicalCircle ξ R θ)| +
      |v (physicalCircle ξ R θ)| ≤ b)
    (hderiv : ∀ θ : ℝ, ‖fderiv ℝ Su (physicalCircle ξ R θ)‖ +
      ‖fderiv ℝ Sv (physicalCircle ξ R θ)‖ ≤ D) :
    |∫ θ in -Real.pi..Real.pi, R *
      (u (physicalCircle ξ R θ) *
        fderiv ℝ Sv (physicalCircle ξ R θ) (physicalNormal θ) +
       v (physicalCircle ξ R θ) *
        fderiv ℝ Su (physicalCircle ξ R θ) (physicalNormal θ))| ≤
      (2 * Real.pi) * R * b * D := by
  have hpoint (θ : ℝ) :
      |R *
        (u (physicalCircle ξ R θ) *
          fderiv ℝ Sv (physicalCircle ξ R θ) (physicalNormal θ) +
         v (physicalCircle ξ R θ) *
          fderiv ℝ Su (physicalCircle ξ R θ) (physicalNormal θ))| ≤
        R * b * D := by
    have hSu :
        |fderiv ℝ Su (physicalCircle ξ R θ) (physicalNormal θ)| ≤
          ‖fderiv ℝ Su (physicalCircle ξ R θ)‖ := by
      simpa only [Real.norm_eq_abs, physicalNormal_norm, mul_one] using
        (ContinuousLinearMap.le_opNorm
          (fderiv ℝ Su (physicalCircle ξ R θ)) (physicalNormal θ))
    have hSv :
        |fderiv ℝ Sv (physicalCircle ξ R θ) (physicalNormal θ)| ≤
          ‖fderiv ℝ Sv (physicalCircle ξ R θ)‖ := by
      simpa only [Real.norm_eq_abs, physicalNormal_norm, mul_one] using
        (ContinuousLinearMap.le_opNorm
          (fderiv ℝ Sv (physicalCircle ξ R θ)) (physicalNormal θ))
    have hcross :
        |u (physicalCircle ξ R θ)| *
            ‖fderiv ℝ Sv (physicalCircle ξ R θ)‖ +
          |v (physicalCircle ξ R θ)| *
            ‖fderiv ℝ Su (physicalCircle ξ R θ)‖ ≤
        (|u (physicalCircle ξ R θ)| + |v (physicalCircle ξ R θ)|) *
          (‖fderiv ℝ Su (physicalCircle ξ R θ)‖ +
           ‖fderiv ℝ Sv (physicalCircle ξ R θ)‖) := by
      nlinarith [
        mul_nonneg (abs_nonneg (u (physicalCircle ξ R θ)))
          (norm_nonneg (fderiv ℝ Su (physicalCircle ξ R θ))),
        mul_nonneg (abs_nonneg (v (physicalCircle ξ R θ)))
          (norm_nonneg (fderiv ℝ Sv (physicalCircle ξ R θ)))]
    have hprod :
        (|u (physicalCircle ξ R θ)| + |v (physicalCircle ξ R θ)|) *
          (‖fderiv ℝ Su (physicalCircle ξ R θ)‖ +
           ‖fderiv ℝ Sv (physicalCircle ξ R θ)‖) ≤ b * D :=
      mul_le_mul (hval θ) (hderiv θ)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) hb
    have hsum :
        |u (physicalCircle ξ R θ) *
            fderiv ℝ Sv (physicalCircle ξ R θ) (physicalNormal θ) +
          v (physicalCircle ξ R θ) *
            fderiv ℝ Su (physicalCircle ξ R θ) (physicalNormal θ)| ≤
          b * D := by
      calc
        _ ≤ |u (physicalCircle ξ R θ) *
                fderiv ℝ Sv (physicalCircle ξ R θ) (physicalNormal θ)| +
              |v (physicalCircle ξ R θ) *
                fderiv ℝ Su (physicalCircle ξ R θ) (physicalNormal θ)| :=
          abs_add_le _ _
        _ ≤ |u (physicalCircle ξ R θ)| *
                ‖fderiv ℝ Sv (physicalCircle ξ R θ)‖ +
              |v (physicalCircle ξ R θ)| *
                ‖fderiv ℝ Su (physicalCircle ξ R θ)‖ := by
          simp only [abs_mul]
          exact add_le_add
            (mul_le_mul_of_nonneg_left hSv (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hSu (abs_nonneg _))
        _ ≤ b * D := hcross.trans hprod
    rw [abs_mul, abs_of_nonneg hR]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsum hR
  have hconst : 0 ≤ R * b * D :=
    mul_nonneg (mul_nonneg hR hb) hD
  have hi :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -Real.pi) (b := Real.pi) (C := R * b * D)
      (f := fun θ : ℝ => R *
        (u (physicalCircle ξ R θ) *
          fderiv ℝ Sv (physicalCircle ξ R θ) (physicalNormal θ) +
         v (physicalCircle ξ R θ) *
          fderiv ℝ Su (physicalCircle ξ R θ) (physicalNormal θ)))
      (fun θ _ => by
        simpa only [Real.norm_eq_abs] using hpoint θ)
  have hlength : |Real.pi - (-Real.pi)| = 2 * Real.pi := by
    rw [abs_of_nonneg (by linarith [Real.pi_pos])]
    ring
  calc
    _ ≤ (R * b * D) * |Real.pi - (-Real.pi)| := by
      simpa only [Real.norm_eq_abs] using hi
    _ = (2 * Real.pi) * R * b * D := by
      rw [hlength]
      ring

end RadialPower.ProjectedLinear
