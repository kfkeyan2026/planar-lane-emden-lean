import LinearDiskGreen
import LinearLocalC2Extension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set MeasureTheory InnerProductSpace DifferentialGeometry.Analysis
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear

/-- The coupled Green identity needs only the actual interior C2 regularity
of the unknown pair. The domain is the original open set. -/
theorem coupled_weighted_mass_identity_local {Ω : Set ℂ}
    (hΩ : IsOpen Ω) {u v Su Sv f g A B A0 B0 h1 h2 : ℂ → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (hSu : ContDiff ℝ 2 Su) (hSv : ContDiff ℝ 2 Sv)
    {R su sv : ℝ} (hR : 0 < R) (hD : Metric.closedBall (0 : ℂ) R ⊆ Ω)
    (hpu : ∀ z ∈ Metric.closedBall (0 : ℂ) R, -Laplacian.laplacian u z = f z)
    (hpv : ∀ z ∈ Metric.closedBall (0 : ℂ) R, -Laplacian.laplacian v z = g z)
    (hpSu : ∀ z ∈ Metric.closedBall (0 : ℂ) R, -Laplacian.laplacian Su z = A0 z * Sv z)
    (hpSv : ∀ z ∈ Metric.closedBall (0 : ℂ) R, -Laplacian.laplacian Sv z = B0 z * Su z)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) R, f z = A z * v z + h1 z)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) R, g z = B z * u z + h2 z)
    (hbSu : ∀ θ : ℝ, Su (Complex.polarCoord.symm (R,θ)) = su)
    (hbSv : ∀ θ : ℝ, Sv (Complex.polarCoord.symm (R,θ)) = sv) :
    sv * (∫ z in Metric.closedBall (0 : ℂ) R, f z) +
      su * (∫ z in Metric.closedBall (0 : ℂ) R, g z) +
      (∫ θ in -Real.pi..Real.pi, R *
        (u (Complex.polarCoord.symm (R,θ)) * fderiv ℝ Sv (Complex.polarCoord.symm (R,θ)) (Complex.polarCoord.symm (1,θ)) +
         v (Complex.polarCoord.symm (R,θ)) * fderiv ℝ Su (Complex.polarCoord.symm (R,θ)) (Complex.polarCoord.symm (1,θ)))) =
    ∫ z in Metric.closedBall (0 : ℂ) R,
      Sv z * h1 z + Su z * h2 z + (A z - A0 z) * Sv z * v z + (B z - B0 z) * Su z * u z := by
  obtain ⟨U,hU,_hcU,heU⟩ := exists_C2_eq_near_closedBall_of_open hR.le hΩ hu hD
  obtain ⟨V,hV,_hcV,heV⟩ := exists_C2_eq_near_closedBall_of_open hR.le hΩ hv hD
  have hUval (z : ℂ) (hz : z∈Metric.closedBall (0 : ℂ) R) : U z=u z := (heU z hz).eq_of_nhds
  have hVval (z : ℂ) (hz : z∈Metric.closedBall (0 : ℂ) R) : V z=v z := (heV z hz).eq_of_nhds
  have hUp (z : ℂ) (hz : z∈Metric.closedBall (0 : ℂ) R) : -Laplacian.laplacian U z=f z := by
    rw [(laplacian_congr_nhds (heU z hz)).eq_of_nhds]
    exact hpu z hz
  have hVp (z : ℂ) (hz : z∈Metric.closedBall (0 : ℂ) R) : -Laplacian.laplacian V z=g z := by
    rw [(laplacian_congr_nhds (heV z hz)).eq_of_nhds]
    exact hpv z hz
  have hfe (z : ℂ) (hz : z∈Metric.closedBall (0 : ℂ) R) : f z=A z*V z+h1 z := by
    rw [hVval z hz]
    exact hf z hz
  have hge (z : ℂ) (hz : z∈Metric.closedBall (0 : ℂ) R) : g z=B z*U z+h2 z := by
    rw [hUval z hz]
    exact hg z hz
  have h := coupled_weighted_mass_identity hU hV hSu hSv hR hUp hVp hpSu hpSv hfe hge hbSu hbSv
  have hb (θ : ℝ) : Complex.polarCoord.symm (R,θ)∈Metric.closedBall (0 : ℂ) R := by
    simp [Complex.polarCoord_symm_apply,abs_of_pos hR]
  have hboundary :
      (∫ θ in -Real.pi..Real.pi, R *
        (U (Complex.polarCoord.symm (R,θ)) * fderiv ℝ Sv (Complex.polarCoord.symm (R,θ)) (Complex.polarCoord.symm (1,θ)) +
         V (Complex.polarCoord.symm (R,θ)) * fderiv ℝ Su (Complex.polarCoord.symm (R,θ)) (Complex.polarCoord.symm (1,θ)))) =
      ∫ θ in -Real.pi..Real.pi, R *
        (u (Complex.polarCoord.symm (R,θ)) * fderiv ℝ Sv (Complex.polarCoord.symm (R,θ)) (Complex.polarCoord.symm (1,θ)) +
         v (Complex.polarCoord.symm (R,θ)) * fderiv ℝ Su (Complex.polarCoord.symm (R,θ)) (Complex.polarCoord.symm (1,θ))) := by
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [hUval _ (hb θ),hVval _ (hb θ)]
  rw [hboundary] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro z hz
  dsimp only
  rw [hUval z hz,hVval z hz]

end RadialPower.ProjectedLinear
