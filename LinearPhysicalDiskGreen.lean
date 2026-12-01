import LinearLocalDiskGreen
import LinearPhysicalDiskChart

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def physicalCircle (ξ : Plane) (R θ : ℝ) : Plane :=
  physicalComplexChart ξ (Complex.polarCoord.symm (R,θ))

def physicalNormal (θ : ℝ) : Plane :=
  complexPlaneIsometry (Complex.polarCoord.symm (1,θ))

theorem physicalNormal_norm (θ : ℝ) : ‖physicalNormal θ‖=1 := by
  change ‖complexPlaneIsometry (Complex.polarCoord.symm (1,θ))‖=1
  rw [complexPlaneIsometry.norm_map]
  simp [Complex.polarCoord_symm_apply]

theorem physicalCircle_radius (ξ : Plane) {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    ‖physicalCircle ξ R θ-ξ‖=R := by
  simp [physicalCircle,physicalComplexChart,complexPlaneIsometry.norm_map,
    Complex.polarCoord_symm_apply,abs_of_nonneg hR]

/-- The literal physical-ball weighted Green identity with the two distinct
finite-parameter boundary constants. Its equations and coefficients are local. -/
theorem physical_coupled_weighted_mass_identity {Ω : Set Plane}
    (hΩ : IsOpen Ω) {u v Su Sv f g A B A0 B0 h1 h2 : Plane → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (hSu : ContDiff ℝ 2 Su) (hSv : ContDiff ℝ 2 Sv)
    {ξ : Plane} {R su sv : ℝ} (hR : 0 < R) (hD : Metric.closedBall ξ R ⊆ Ω)
    (hpu : ∀ x ∈ Metric.closedBall ξ R, -Laplacian.laplacian u x = f x)
    (hpv : ∀ x ∈ Metric.closedBall ξ R, -Laplacian.laplacian v x = g x)
    (hpSu : ∀ x ∈ Metric.closedBall ξ R, -Laplacian.laplacian Su x = A0 x * Sv x)
    (hpSv : ∀ x ∈ Metric.closedBall ξ R, -Laplacian.laplacian Sv x = B0 x * Su x)
    (hf : ∀ x ∈ Metric.closedBall ξ R, f x = A x * v x + h1 x)
    (hg : ∀ x ∈ Metric.closedBall ξ R, g x = B x * u x + h2 x)
    (hbSu : ∀ θ : ℝ, Su (physicalCircle ξ R θ) = su)
    (hbSv : ∀ θ : ℝ, Sv (physicalCircle ξ R θ) = sv) :
    sv * (∫ x in Metric.closedBall ξ R, f x) +
      su * (∫ x in Metric.closedBall ξ R, g x) +
      (∫ θ in -Real.pi..Real.pi, R *
        (u (physicalCircle ξ R θ) * fderiv ℝ Sv (physicalCircle ξ R θ) (physicalNormal θ) +
         v (physicalCircle ξ R θ) * fderiv ℝ Su (physicalCircle ξ R θ) (physicalNormal θ))) =
    ∫ x in Metric.closedBall ξ R,
      Sv x * h1 x + Su x * h2 x + (A x - A0 x) * Sv x * v x + (B x - B0 x) * Su x * u x := by
  have hc : ContDiff ℝ 2 (physicalComplexChart ξ) := by
    exact contDiff_const.add complexPlaneIsometry.toContinuousLinearEquiv.contDiff
  have hΩc := hΩ.preimage (physicalComplexChart_continuous ξ)
  have huc : ContDiffOn ℝ 2 (fun z => u (physicalComplexChart ξ z))
      ((physicalComplexChart ξ) ⁻¹' Ω) := hu.comp hc.contDiffOn (fun _ hz => hz)
  have hvc : ContDiffOn ℝ 2 (fun z => v (physicalComplexChart ξ z))
      ((physicalComplexChart ξ) ⁻¹' Ω) := hv.comp hc.contDiffOn (fun _ hz => hz)
  have hz (z : ℂ) (hz : z∈Metric.closedBall (0 : ℂ) R) :
      physicalComplexChart ξ z∈Metric.closedBall ξ R := (physicalComplexChart_ball z).mpr hz
  have hpc (w F : Plane → ℝ)
      (hw : ∀ x∈Metric.closedBall ξ R,-Laplacian.laplacian w x=F x)
      (z : ℂ) (hzz : z∈Metric.closedBall (0 : ℂ) R) :
      -Laplacian.laplacian (fun q => w (physicalComplexChart ξ q)) z=F (physicalComplexChart ξ z) := by
    rw [laplacian_physicalComplexChart]
    exact hw _ (hz z hzz)
  have h := coupled_weighted_mass_identity_local hΩc huc hvc (hSu.comp hc) (hSv.comp hc) hR
    (fun z hzz => hD (hz z hzz)) (hpc u f hpu) (hpc v g hpv)
    (hpc Su (fun x => A0 x*Sv x) hpSu) (hpc Sv (fun x => B0 x*Su x) hpSv)
    (fun z hzz => hf _ (hz z hzz)) (fun z hzz => hg _ (hz z hzz)) hbSu hbSv
  have hDSv (z w : ℂ) :
      fderiv ℝ (fun q => Sv (physicalComplexChart ξ q)) z w =
        fderiv ℝ Sv (physicalComplexChart ξ z) (complexPlaneIsometry w) :=
    fderiv_physicalComplexChart (hSv.differentiable (by norm_num)).differentiableAt w
  have hDSu (z w : ℂ) :
      fderiv ℝ (fun q => Su (physicalComplexChart ξ q)) z w =
        fderiv ℝ Su (physicalComplexChart ξ z) (complexPlaneIsometry w) :=
    fderiv_physicalComplexChart (hSu.differentiable (by norm_num)).differentiableAt w
  simp only [Function.comp_def] at h
  simp_rw [hDSv,hDSu] at h
  rw [integral_physicalComplexChart f ξ R,integral_physicalComplexChart g ξ R,
    integral_physicalComplexChart (fun x =>
      Sv x*h1 x+Su x*h2 x+(A x-A0 x)*Sv x*v x+(B x-B0 x)*Su x*u x) ξ R]
  exact h

end RadialPower.ProjectedLinear
