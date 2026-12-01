import ProjectionWeakActualProjection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionWeak

/-- A genuine H01 function with zero compact-test weak Laplacian vanishes a.e.
The passage to all H01 tests is proved using the accepted density theorem. -/
theorem h01_ae_zero_of_compact_test_harmonic {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {w : Plane → ℝ}
    (hw0 : DeGiorgi.MemH01 w Ω) (hw : DeGiorgi.MemW1pWitness 2 w Ω)
    (htest : ∀ (φ : Plane → ℝ), DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, ⟪hw.weakGrad x, DeGiorgi.smoothGradField φ x⟫_ℝ) = 0) :
    w =ᵐ[volume.restrict Ω] 0 := by
  have hfull := DeGiorgi.bilinFormOfCoeff_eq_of_isSmoothTestOn
    hΩ (identityCoeff Ω) (fun _ : Plane → ℝ => (0 : ℝ))
    (by intro u v _ _; simp) (by intro c u _; simp) 0
    (by intro v _ hv; simp) hw
    (by intro φ hφ; rw [identityCoeff_bilinear]; exact htest φ hφ)
  have hself : DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) hw hw = 0 :=
    hfull hw w hw0 hw
  have hstab := DeGiorgi.weakSolution_stability (identityCoeff Ω) hw0 hw
    (rhs := fun _ : Plane → ℝ => (0 : ℝ)) (C_F := 0) (by norm_num)
    (by intro φ hφ hφw; simp) hself
  have hseminorm :
      (∫ x, ‖hw.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1/(2 : ℝ)) = 0 := by
    apply le_antisymm
    · simpa only [mul_zero] using hstab
    · positivity
  apply DeGiorgi.ae_eq_zero_of_memH01_of_gradLpOfWitness_eq_zero
    (by norm_num : 2 ≤ 2) hΩ hΩb hw0 hw
  apply norm_eq_zero.mp
  simpa only [DeGiorgi.norm_gradLpOfWitness_eq hw] using hseminorm

/-- Equality of the literal compact-test source integrals determines an H01
solution uniquely, independently of the selected Sobolev witnesses. -/
theorem h01_poisson_compact_test_unique {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {f u v : Plane → ℝ}
    (hu0 : DeGiorgi.MemH01 u Ω) (hv0 : DeGiorgi.MemH01 v Ω)
    (hu : DeGiorgi.MemW1pWitness 2 u Ω) (hv : DeGiorgi.MemW1pWitness 2 v Ω)
    (huEq : ∀ (φ : Plane → ℝ), DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, ⟪hu.weakGrad x, DeGiorgi.smoothGradField φ x⟫_ℝ) =
        ∫ x in Ω, f x*φ x)
    (hvEq : ∀ (φ : Plane → ℝ), DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, ⟪hv.weakGrad x, DeGiorgi.smoothGradField φ x⟫_ℝ) =
        ∫ x in Ω, f x*φ x) :
    u =ᵐ[volume.restrict Ω] v := by
  let hsadd := hu.add (hv.smul (-1))
  let hs : DeGiorgi.MemW1pWitness 2 (fun x => u x-v x) Ω := {
    memLp := by simpa only [neg_mul, one_mul, sub_eq_add_neg] using hsadd.memLp
    weakGrad := hsadd.weakGrad
    weakGrad_component_memLp := hsadd.weakGrad_component_memLp
    isWeakGrad := by
      simpa only [neg_mul, one_mul, sub_eq_add_neg] using hsadd.isWeakGrad }
  have hz := h01_ae_zero_of_compact_test_harmonic hΩ hΩb (hu0.sub hv0) hs (by
    intro φ hφ
    let hφ₁ := DeGiorgi.smoothTestWitness hΩ hφ
    calc
      _ = DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) hsadd hφ₁ :=
        (identityCoeff_bilinear hs hφ₁).symm
      _ = DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) hu hφ₁ +
          (-1)*DeGiorgi.bilinFormOfCoeff (identityCoeff Ω) hv hφ₁ := by
        rw [DeGiorgi.bilinFormOfCoeff_add_left, DeGiorgi.bilinFormOfCoeff_smul_left]
      _ = 0 := by
        rw [identityCoeff_bilinear, identityCoeff_bilinear]
        change (∫ x in Ω, ⟪hu.weakGrad x, DeGiorgi.smoothGradField φ x⟫_ℝ) +
          (-1)*(∫ x in Ω, ⟪hv.weakGrad x, DeGiorgi.smoothGradField φ x⟫_ℝ) = 0
        rw [huEq φ hφ, hvEq φ hφ]
        ring)
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp hx

end RadialPower.ProjectionWeak

#print axioms RadialPower.ProjectionWeak.h01_ae_zero_of_compact_test_harmonic
#print axioms RadialPower.ProjectionWeak.h01_poisson_compact_test_unique
