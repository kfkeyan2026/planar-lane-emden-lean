import ProjectionWeakForcingReduction
import ProjectionCLMVariationalDensity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace BigOperators
namespace RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A genuine smooth-test equation with W12 vector forcing extends to all
H01 tests. True integration by parts gives the sign g-div(F), followed by
the previously proved strong H01 density theorem. -/
theorem sobolev_forcing_extends_to_H01 {Ω : Set E} (hΩ : IsOpen Ω)
    {A : E → E →L[ℝ] E} (hA : Continuous A) {M : ℝ} (hM : ∀ x∈Ω, ‖A x‖ ≤ M)
    {u : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω) {F : E → E} {g : E → ℝ}
    (wF : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => F x j) Ω)
    (hg : MemLp g 2 (volume.restrict Ω))
    (htest : ∀ φ : E → ℝ, DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, ⟪A x (w.weakGrad x),DeGiorgi.smoothGradField φ x⟫_ℝ) =
        (∫ x in Ω, ⟪F x,DeGiorgi.smoothGradField φ x⟫_ℝ)+∫ x in Ω, g x*φ x) :
    ∀ φ : E → ℝ, DeGiorgi.MemH01 φ Ω →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ Ω,
      (∫ x in Ω, ⟪A x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
        (∫ x in Ω, ⟪F x,wφ.weakGrad x⟫_ℝ)+∫ x in Ω, g x*φ x := by
  have hdiv : MemLp (fun x => ∑ j, (wF j).weakGrad x j) 2 (volume.restrict Ω) :=
    memLp_finsetSum _ (fun j _ => (wF j).weakGrad_component_memLp j)
  have hsmooth : ∀ φ : E → ℝ, DeGiorgi.IsSmoothTestOn Ω φ →
      (∫ x in Ω, ⟪A x (w.weakGrad x),DeGiorgi.smoothGradField φ x⟫_ℝ) =
        ∫ x in Ω, (g x-∑ j, (wF j).weakGrad x j)*φ x := by
    intro φ hφ
    have hφ0 := DeGiorgi.smoothTest_memH01 hΩ hφ
    let wφ := DeGiorgi.smoothTestWitness hΩ hφ
    have hF := sobolev_forcing_integral_H01 hΩ wF hφ0 wφ
    rw [htest φ hφ]
    change (∫ x in Ω, ⟪F x,wφ.weakGrad x⟫_ℝ)+∫ x in Ω, g x*φ x = _
    rw [hF]
    simp_rw [sub_mul]
    rw [integral_sub (real_mul_integrable_L2 hg wφ.memLp)
      (real_mul_integrable_L2 hdiv wφ.memLp)]
    ring
  have hscalar := clm_l2_forcing_extends_to_h01 hΩ hA hM (hg.sub hdiv) w hsmooth
  intro φ hφ wφ
  rw [(hscalar φ hφ wφ).2.2,sobolev_forcing_integral_H01 hΩ wF hφ wφ]
  simp_rw [Pi.sub_apply,sub_mul]
  rw [integral_sub (real_mul_integrable_L2 hg wφ.memLp)
    (real_mul_integrable_L2 hdiv wφ.memLp)]
  ring

end RadialPower.ProjectionBoundaryRegularity
