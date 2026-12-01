import LinearPhysicalDiskGreen
import LinearActualDilationPDE
import LinearDilationRadialIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
open Geometric ProjectionCell
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The exact matched cells supply the C2 dilation tests and their actual
local linearized equations. Both dilation components use the factor p. -/
theorem actual_matched_dilation_equations {n : ℕ} (p κ : ℝ)
    (hp : 1 < p) (hq : 1 < κ*p) (hp2 : 2 < p) (hq2 : 2 < κ*p)
    (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) (i : Fin n) :
    let Su := matchedDilationU p κ hp hq (z i).2 (z i).1 (ξ i)
    let Sv := matchedDilationV p κ hp hq (z i).2 (z i).1 (ξ i)
    ContDiff ℝ 2 Su ∧ ContDiff ℝ 2 Sv ∧ ∀ x : Plane,
      -Laplacian.laplacian Su x = p*(max (matchedCellV p κ hp hq ξ z i x) 0)^(p-1)*Sv x ∧
      -Laplacian.laplacian Sv x = (κ*p)*(max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p-1)*Su x := by
  exact actual_physical_dilations_PDE (matchedProfile p κ (z i).2 hp hq)
    hp2 hq2 (p*concentrationRate κ+(z i).1) (ξ i)

/-- The true finite-p radial flux identity. The test equations and the exact
two boundary weights are consequences, not additional assumptions. -/
theorem matched_dilation_weighted_mass_identity {Ω : Set Plane} (hΩ : IsOpen Ω)
    {n : ℕ} (p κ : ℝ) (hp : 1 < p) (hq : 1 < κ*p) (hp2 : 2 < p) (hq2 : 2 < κ*p)
    (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) (i : Fin n)
    {R : ℝ} (hR : 0 < R) (hD : Metric.closedBall (ξ i) R ⊆ Ω)
    {u v f g A B h1 h2 : Plane → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (hpu : ∀ x∈Metric.closedBall (ξ i) R,-Laplacian.laplacian u x=f x)
    (hpv : ∀ x∈Metric.closedBall (ξ i) R,-Laplacian.laplacian v x=g x)
    (hf : ∀ x∈Metric.closedBall (ξ i) R,f x=A x*v x+h1 x)
    (hg : ∀ x∈Metric.closedBall (ξ i) R,g x=B x*u x+h2 x) :
    let Su := matchedDilationU p κ hp hq (z i).2 (z i).1 (ξ i)
    let Sv := matchedDilationV p κ hp hq (z i).2 (z i).1 (ξ i)
    let A0 := fun x => p*(max (matchedCellV p κ hp hq ξ z i x) 0)^(p-1)
    let B0 := fun x => (κ*p)*(max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p-1)
    let su := Su (physicalCircle (ξ i) R 0)
    let sv := Sv (physicalCircle (ξ i) R 0)
    sv*(∫ x in Metric.closedBall (ξ i) R,f x)+su*(∫ x in Metric.closedBall (ξ i) R,g x)+
      (∫ θ in -Real.pi..Real.pi,R*(u (physicalCircle (ξ i) R θ)*
        fderiv ℝ Sv (physicalCircle (ξ i) R θ) (physicalNormal θ)+
        v (physicalCircle (ξ i) R θ)*fderiv ℝ Su (physicalCircle (ξ i) R θ) (physicalNormal θ))) =
      ∫ x in Metric.closedBall (ξ i) R,
        Sv x*h1 x+Su x*h2 x+(A x-A0 x)*Sv x*v x+(B x-B0 x)*Su x*u x := by
  dsimp only
  have hC := actual_matched_dilation_equations p κ hp hq hp2 hq2 ξ z i
  have hb (θ : ℝ) := matched_dilations_radial p κ hp hq (z i).2 (z i).1 (ξ i)
    (physicalCircle (ξ i) R θ) (physicalCircle (ξ i) R 0)
    ((physicalCircle_radius (ξ i) hR.le θ).trans (physicalCircle_radius (ξ i) hR.le 0).symm)
  exact physical_coupled_weighted_mass_identity hΩ hu hv hC.1 hC.2.1 hR hD hpu hpv
    (fun x _ => (hC.2.2 x).1) (fun x _ => (hC.2.2 x).2) hf hg
    (fun θ => (hb θ).1) (fun θ => (hb θ).2)

end RadialPower.ProjectedLinear
