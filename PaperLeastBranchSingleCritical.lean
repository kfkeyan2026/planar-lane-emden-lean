import PaperRobinCompactMinima
import PaperFirstCorrectionSingleAlgebra
import PaperMainPropertiesSameConstruction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal
namespace PlanarArxiv.GroundStateBranches
open PlanarPDE.NormalizedBoundary PlanarArxiv.Construction PlanarArxiv.Perron
open RadialPower.Matching RadialPower.ReducedEquations
open PlanarArxiv.BoundaryGeometry.HolderGeometry
local notation "Plane" => PlanarPDE.Plane

theorem single_minimum_configuration (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) {a:Plane} (ha:a∈robinMinima D hg)
    (L:Plane≃L[ℝ]Plane) (hL:HasFDerivAt
      (gradient (canonicalRobin D.isOpen (D.compact.isBounded.subset subset_closure) hg)) L.toContinuousLinearMap a) :
    let hb:=D.compact.isBounded.subset subset_closure
    let ξ:Fin 1→Plane:=fun _=>a
    ξ∈admissibleConfigurations 1 D.region ∧ canonicalInteractionGradient D.isOpen hb hg ξ=0 ∧
      ∃L₁:(Fin 1→Plane)≃L[ℝ](Fin 1→Plane),HasFDerivAt (canonicalInteractionGradient D.isOpen hb hg) L₁.toContinuousLinearMap ξ := by
  intro hb ξ
  let R:=canonicalRobin D.isOpen hb hg
  have hadm:ξ∈admissibleConfigurations 1 D.region:=⟨fun _=>ha.1,fun i j hij=>(hij (Subsingleton.elim i j)).elim⟩
  have hmin:IsLocalMin R a:=by
    filter_upwards [D.isOpen.mem_nhds ha.1] with y hy
    change R a≤R y
    dsimp only [R]
    rw [canonicalRobin_eq_actual D hg ha.1,canonicalRobin_eq_actual D hg hy]
    exact ha.2.2 (mem_image_of_mem _ hy)
  have hz:gradient R a=0:=by simp only [gradient,hmin.fderiv_eq_zero,map_zero]
  let e: (Fin 1→Plane)≃L[ℝ]Plane:=ContinuousLinearEquiv.funUnique (Fin 1) ℝ Plane
  let T:=(e.trans L).trans e.symm
  have hG:canonicalInteractionGradient D.isOpen hb hg =ᶠ[𝓝 ξ]
      (fun x=>e.symm (gradient R (e x))):=by
    filter_upwards [(admissibleConfigurations_isOpen D.isOpen).mem_nhds hadm] with x hx
    funext i
    rw [canonicalInteractionGradient_single D.isOpen hb hg hx i,smoothGradField_eq_gradient]
    change gradient R (x i)=gradient R (x default)
    rw [Subsingleton.elim i default]
  refine ⟨hadm,?_,T,?_⟩
  · have he:=hG.self_of_nhds
    rw [he]
    change e.symm (gradient R a)=0
    rw [hz,map_zero]
  · have hbase:HasFDerivAt (gradient R) L.toContinuousLinearMap (e ξ):=hL
    have h1:HasFDerivAt (fun x=>gradient R (e x)) (L.toContinuousLinearMap.comp e.toContinuousLinearMap) ξ:=
      hbase.comp ξ e.hasFDerivAt
    exact ((e.symm.hasFDerivAt.comp ξ h1).congr_of_eventuallyEq hG)

theorem nondegenerate_minimum_actual_family (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1) (hconn:IsPreconnected D.region) {k₀ k₁:ℝ} (hk₀:0<k₀) (hk:k₀≤k₁)
    {a:Plane} (ha:a∈robinMinima D hg) (L:Plane≃L[ℝ]Plane)
    (hL:HasFDerivAt (gradient (canonicalRobin D.isOpen (D.compact.isBounded.subset subset_closure) hg))
      L.toContinuousLinearMap a) :
    let hb:=D.compact.isBounded.subset subset_closure
    ∃T:(Fin 1→Plane)≃L[ℝ](Fin 1→Plane),∃m η:ℝ,2 < m ∧ 0<η ∧ η<1 ∧
      SameConstructionMainProperties D.isOpen hb hg k₀ k₁ m η (fun _:Fin 1=>a) T := by
  obtain ⟨hadm,hcrit,T,hH⟩:=single_minimum_configuration D hg ha L hL
  exact ⟨T,original_main_properties_same_construction D.isOpen _ hg hholder hα hα1 hconn hk₀ hk hadm T hH hcrit⟩

end PlanarArxiv.GroundStateBranches
