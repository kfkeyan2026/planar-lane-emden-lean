import PaperC2HolderSmallSlope
import AnnulusNonuniquenessDomain

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

theorem holder_geometry_of_C4 {Ω:Set PlanarPDE.Plane} {x:PlanarPDE.Plane} {α:ℝ≥0} (hα:α≤1)
    (h:C4GraphBoundaryAt Ω x):C2alphaGraphBoundaryAt α Ω x:=by
  obtain ⟨e,a,ψ,I,W,c,hW,hI,hψ,hc,hg,hx,hside⟩:=h
  refine ⟨e,a,ψ,I,W,c,hW,hI,hψ.of_le (by norm_num),hc,hg,hx,hside,?_⟩
  have h₁:ContDiffOn ℝ 3 (deriv ψ) I:=hψ.deriv_of_isOpen hI (by norm_num)
  have h₂:ContDiffOn ℝ 1 (deriv (deriv ψ)) I:=h₁.deriv_of_isOpen hI (by norm_num)
  exact HolderGerm.of_contDiffAt hα ((h₂ c hc).contDiffAt (hI.mem_nhds hc))

theorem annulus_holder_geometry {r b:ℝ} (hr:0<r) (hrb:r<b) {α:ℝ≥0} (hα:α≤1):
    ∀x∈frontier (annulus r b),C2alphaGraphBoundaryAt α (annulus r b) x:=
  fun x hx=>holder_geometry_of_C4 hα (annulus_C4_graph hr hrb x hx)

end PlanarArxiv.AnnularGreen
