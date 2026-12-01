import MatchingConfiguration

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set RadialShooting RadialPower.ProjectionCell
open scoped ContDiff

namespace RadialPower.Matching

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def physicalMatchingL {n : ℕ} (p κ : ℝ)
    (z : (Fin n → Plane) → (Fin n → ℝ × ℝ))
    (j : Fin n) (ξ : Fin n → Plane) : ℝ :=
  p * concentrationRate κ + (z ξ j).1

def physicalMatchingS {n : ℕ} (p κ : ℝ)
    (z : (Fin n → Plane) → (Fin n → ℝ × ℝ))
    (j : Fin n) (ξ : Fin n → Plane) : ℝ :=
  massRatioParameter globalSolution κ + (z ξ j).2 / p

theorem physical_matching_derivative_bound {n : ℕ} {p κ A C : ℝ}
    (hp : 1 ≤ p)
    {R : Plane → ℝ} {G : Plane → Plane → ℝ}
    {z : (Fin n → Plane) → (Fin n → ℝ × ℝ)}
    {ξ : Fin n → Plane}
    (hz : ContDiffAt ℝ 1 z ξ)
    (h0 : ContDiffAt ℝ 1 (leadingConfiguration κ R G) ξ)
    (hA : ‖fderiv ℝ (leadingConfiguration κ R G) ξ‖ ≤ A)
    (hC :
      ‖fderiv ℝ (fun η => z η - leadingConfiguration κ R G η) ξ‖ ≤ C / p)
    (j : Fin n) :
    ‖fderiv ℝ (physicalMatchingL p κ z j) ξ‖ +
        p ^ 2 * ‖fderiv ℝ (physicalMatchingS p κ z j) ξ‖ ≤
      A + 2 * C := by
  classical
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  have hz' : DifferentiableAt ℝ z ξ :=
    hz.differentiableAt (by norm_num)
  have h0' : DifferentiableAt ℝ (leadingConfiguration κ R G) ξ :=
    h0.differentiableAt (by norm_num)

  let E : (Fin n → Plane) → (Fin n → ℝ × ℝ) :=
    fun η => z η - leadingConfiguration κ R G η
  have hE : DifferentiableAt ℝ E ξ := hz'.sub h0'
  have hEC : ‖fderiv ℝ E ξ‖ ≤ C / p := hC
  have hCdiv : 0 ≤ C / p := (norm_nonneg _).trans hEC
  have hC_nonneg : 0 ≤ C := by
    have h := mul_nonneg hCdiv hp_pos.le
    rwa [div_mul_cancel₀ C hp_ne] at h

  let Q₁ : (Fin n → ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj j)
  let Q₂ : (Fin n → ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.proj j)

  have hQ₁ : ‖Q₁‖ ≤ 1 := by
    apply Q₁.opNorm_le_bound (by norm_num)
    intro v
    change ‖(v j).1‖ ≤ 1 * ‖v‖
    simpa only [one_mul] using
      (norm_fst_le (v j)).trans (norm_le_pi_norm v j)
  have hQ₂ : ‖Q₂‖ ≤ 1 := by
    apply Q₂.opNorm_le_bound (by norm_num)
    intro v
    change ‖(v j).2‖ ≤ 1 * ‖v‖
    simpa only [one_mul] using
      (norm_snd_le (v j)).trans (norm_le_pi_norm v j)

  have hz_sum :
      fderiv ℝ z ξ =
        fderiv ℝ E ξ + fderiv ℝ (leadingConfiguration κ R G) ξ := by
    change fderiv ℝ z ξ =
      fderiv ℝ (z - leadingConfiguration κ R G) ξ +
        fderiv ℝ (leadingConfiguration κ R G) ξ
    rw [fderiv_sub hz' h0']
    abel
  have hz_bound : ‖fderiv ℝ z ξ‖ ≤ A + C / p := by
    rw [hz_sum]
    exact (norm_add_le _ _).trans (by linarith [hEC, hA])

  have hL :
      HasFDerivAt (physicalMatchingL p κ z j)
        (Q₁.comp (fderiv ℝ z ξ)) ξ := by
    convert! (Q₁.hasFDerivAt.comp ξ hz'.hasFDerivAt).const_add
      (p * concentrationRate κ) using 1
  have hL_bound :
      ‖fderiv ℝ (physicalMatchingL p κ z j) ξ‖ ≤ A + C / p := by
    rw [hL.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hQ₁).trans hz_bound)

  let T : (Fin n → ℝ × ℝ) →L[ℝ] ℝ := p⁻¹ • Q₂
  have hT : ‖T‖ ≤ p⁻¹ := by
    dsimp [T]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_pos)]
    exact (mul_le_mul_of_nonneg_left hQ₂ (inv_nonneg.mpr hp_pos.le)).trans_eq
      (mul_one _)

  have hS_eq :
      physicalMatchingS p κ z j =
        fun η =>
          (massRatioParameter globalSolution κ + radialT κ / p) + T (E η) := by
    funext η
    change massRatioParameter globalSolution κ + (z η j).2 / p =
      (massRatioParameter globalSolution κ + radialT κ / p) +
        p⁻¹ * ((z η j).2 - (leadingConfiguration κ R G η j).2)
    simp only [leadingConfiguration]
    ring

  have hS :
      HasFDerivAt (physicalMatchingS p κ z j)
        (T.comp (fderiv ℝ E ξ)) ξ := by
    rw [hS_eq]
    convert! (T.hasFDerivAt.comp ξ hE.hasFDerivAt).const_add
      (massRatioParameter globalSolution κ + radialT κ / p) using 1

  have hS_bound :
      ‖fderiv ℝ (physicalMatchingS p κ z j) ξ‖ ≤ p⁻¹ * (C / p) := by
    rw [hS.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hT hEC (norm_nonneg _) (inv_nonneg.mpr hp_pos.le))

  have hscale : p ^ 2 * (p⁻¹ * (C / p)) = C := by
    field_simp [hp_ne]
  have hS_scaled :
      p ^ 2 * ‖fderiv ℝ (physicalMatchingS p κ z j) ξ‖ ≤ C := by
    simpa only [hscale] using
      mul_le_mul_of_nonneg_left hS_bound (sq_nonneg p)
  have hdiv_le : C / p ≤ C := by
    exact (div_le_iff₀ hp_pos).2
      (by nlinarith [mul_nonneg hC_nonneg (sub_nonneg.mpr hp)])

  linarith [hL_bound, hS_scaled, hdiv_le]

end RadialPower.Matching
