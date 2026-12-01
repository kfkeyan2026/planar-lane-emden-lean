import PaperConstructionGreenData
import AnnulusNonuniquenessRotation
import ProjectionClassicalHarmonicUniqueness

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE InnerProductSpace
open scoped Topology
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.NormalizedBoundary PlanarPDE.AnnulusNonuniqueness PlanarArxiv.Construction
open RadialPower.ProjectedLinear
local notation "E" => PlanarPDE.Plane

/-- Simultaneous orthogonal changes of coordinates preserve the genuine
regular part for any invariant domain, including the boundary trace. -/
theorem regularValue_isometry (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (e:E≃ₗᵢ[ℝ]E) (he:∀x,x∈D.region↔e x∈D.region) {a:E} (ha:a∈D.region) :
    EqOn (fun x=>Perron.regularValue D hg (e x) (e a)) (fun x=>Perron.regularValue D hg x a) (closure D.region) := by
  let hb:=D.compact.isBounded.subset subset_closure
  have h₀:=greenRegularPart_spec D.isOpen hb hg a ha
  have h₁:=greenRegularPart_spec D.isOpen hb hg (e a) ((he a).mp ha)
  let F:=greenRegularPart D.isOpen hb hg (e a) ((he a).mp ha)
  have hF:HarmonicOnNhd (F∘e) D.region:=by
    intro x hx
    have hh:=h₁.2.1 _ ((he x).mp hx)
    refine ⟨hh.1.comp x e.toContinuousLinearEquiv.contDiff.contDiffAt,?_⟩
    filter_upwards [e.continuous.continuousAt.preimage_mem_nhds hh.2] with y hy
    exact (e.laplacian_comp F y).trans hy
  apply RadialPower.ProjectionBoundaryRegularity.ClassicalBridge.harmonic_unique_on_closure D.isOpen hb
    (h₁.1.comp e.continuous.continuousOn (symmetry_closure_maps e he)) h₀.1 hF h₀.2.1
  intro x hx
  simp only [Function.comp_apply]
  rw [h₁.2.2 (symmetry_frontier_maps e he hx),h₀.2.2 hx]
  change Real.log (1/‖e x-e a‖)/(2*Real.pi)=Real.log (1/‖x-a‖)/(2*Real.pi)
  rw [←e.map_sub,e.norm_map]

theorem green_isometry (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (e:E≃ₗᵢ[ℝ]E) (he:∀x,x∈D.region↔e x∈D.region) {a x:E} (ha:a∈D.region) (hx:x∈closure D.region):
    Perron.green D hg (e x) (e a)=Perron.green D hg x a := by
  have hh:Perron.regularValue D hg (e x) (e a)=Perron.regularValue D hg x a:=regularValue_isometry D hg e he ha hx
  rw [Perron.green_eq_fundamental_sub_regularValue,Perron.green_eq_fundamental_sub_regularValue,
    ←e.map_sub,e.norm_map,hh]

theorem robin_isometry (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (e:E≃ₗᵢ[ℝ]E) (he:∀x,x∈D.region↔e x∈D.region) {a:E} (ha:a∈D.region):
    Perron.robinValue D hg (e a)=Perron.robinValue D hg a:=
  regularValue_isometry D hg e he ha (subset_closure ha)

end PlanarArxiv.AnnularGreen
