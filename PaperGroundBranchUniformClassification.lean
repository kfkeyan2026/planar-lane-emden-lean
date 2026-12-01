import PaperBranchSelectedIsolation
import PaperGroundBranchPathSelection
import PaperLeastBranchSingleCritical

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal
namespace PlanarArxiv.GroundStateBranches
open PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual PlanarPDE.NormalizedBoundary
open BranchSeparation Perron GroundStateEnergy ProjectedSchur PaperRelativeIndex Concentration
open PlanarArxiv.BoundaryGeometry.HolderGeometry RadialPower.ProjectionWeak
local notation "Plane" => PlanarPDE.Plane

theorem ground_state_families_exist (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1) (hconn:IsPreconnected D.region) {k₀ k₁:ℝ} (hk₀:0<k₀) (hk:k₀≤k₁)
    (hnd:∀x∈robinMinima D hg,∃L:Plane≃L[ℝ]Plane,HasFDerivAt
      (gradient (Construction.canonicalRobin D.isOpen (D.compact.isBounded.subset subset_closure) hg))
      L.toContinuousLinearMap x) :
    (robinMinima D hg).Finite ∧ (robinMinima D hg).Nonempty ∧
    Nonempty ((a:robinMinima D hg)→SelectedPhysicalBranch D hg k₀ k₁ (fun _:Fin 1=>a.val)) := by
  classical
  obtain ⟨hf,he⟩:=finite_nondegenerate_robin_minima D hg hconn hnd
  refine ⟨hf,he,⟨fun a=>Classical.choice ?_⟩⟩
  obtain ⟨L,hL⟩:=hnd a a.property
  obtain ⟨hadm,hcrit,T,hT⟩:=single_minimum_configuration D hg a.property L hL
  exact selected_physical_branch_exists D hg hholder hα hα1 hconn hk₀ hk hadm T hT hcrit

/-- The relative Morse index is one with the Dirichlet Galerkin definition
for every exhaustion by an energy Hilbert basis. -/
def HasRelativeIndexOne (D:Domain) {p q:ℝ} (Z:Solution D p q) (hp:2≤p) (hq:2≤q):Prop:=
  ∀basis:HilbertBasis ℕ ℝ (Energy D.isOpen),∀ᶠn in atTop,IsGreatest (negativeDimensions
    (fun z:PublicHilbertExhaustion.U basis n×PublicHilbertExhaustion.U basis n=>
      physicalHessian (weightV D Z hp) (weightU D Z hq) (z.1,z.2))) (n+1)

theorem uniform_ground_state_classification (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn:IsPreconnected D.region)
    {k₀ k₁:ℝ} (hk₀:0<k₀) (hfin:(robinMinima D hg).Finite)
    (G:(a:robinMinima D hg)→SelectedPhysicalBranch D hg k₀ k₁ (fun _:Fin 1=>a.val))
    (hid:∀a,(G a).identifies) :
    ∃Q:ℝ,∃hP:∀a,(G a).P≤Q,∀ p (hp:Q≤p) (κ:Icc k₀ k₁),
      let W:=fun a=>(G a).W p ((hP a).trans hp) κ
      (∃a,solutionEnergy (W a)=minimumEnergy D p ((κ:ℝ)*p)) ∧
      (∀Z:Solution D p ((κ:ℝ)*p),IsLeastEnergy Z ↔
        ∃a,sameFields Z (W a) ∧ IsLeast (range (fun b=>solutionEnergy (W b))) (solutionEnergy (W a))) ∧
      (∃hp₂:2≤p,∃hq₂:2≤(κ:ℝ)*p,∀Z:Solution D p ((κ:ℝ)*p),IsLeastEnergy Z →
        ClassicalNondegenerate D Z ∧ HasRelativeIndexOne D Z hp₂ hq₂) ∧
      (Subsingleton (robinMinima D hg) → ∀ U V:Solution D p ((κ:ℝ)*p),
        IsLeastEnergy U → IsLeastEnergy V → sameFields U V) := by
  classical
  let := hfin.fintype
  obtain ⟨P₀,hbound⟩:=(Set.finite_range (fun a=>(G a).P)).bddAbove
  let P:=max P₀ (max 2 (2/k₀))
  have hPG (a:robinMinima D hg):(G a).P≤P:=(hbound (mem_range_self a)).trans (le_max_left _ _)
  let W:=fun a p (hp:P≤p) κ=>(G a).W p ((hPG a).trans hp) κ
  obtain ⟨Q,hQ,hclass⟩:=uniform_coverage_of_minimum_identification D hg hconn hk₀ W (by
    intro p hp hpt κ hp₁ hq₁ Z a A he
    apply hid a p (fun n=>(hPG a).trans (hp n)) hpt κ hp₁ hq₁ Z A
    simpa using he)
  refine ⟨Q,fun a=>(hPG a).trans hQ,?_⟩
  intro p hp κ W'
  have hpP:=hQ.trans hp
  have hp₂:2≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hpκ:2/k₀≤p:=(le_max_right _ _).trans ((le_max_right _ _).trans hpP)
  have hq₂:2≤(κ:ℝ)*p:=((div_le_iff₀ hk₀).mp hpκ).trans (by
    rw [mul_comm p];exact mul_le_mul_of_nonneg_right κ.property.1 (by linarith))
  have hc:=hclass p hpP hp κ
  obtain ⟨hm,he,hn⟩:=least_energy_branch_selection D hg hconn hp₂ hq₂ W' hc
  refine ⟨hm,he,⟨hp₂,hq₂,?_⟩,?_⟩
  · intro Z hZ
    have hnd:=hn Z hZ (fun a=>(G a).ndeg _ _ _)
    exact ⟨hnd,(actual_least_energy_relative_index D hg hconn hp₂ hq₂ Z hZ).2.1 hnd⟩
  · intro hs U V hU hV
    obtain ⟨a,ha⟩:=hc U hU
    obtain ⟨b,hb⟩:=hc V hV
    obtain rfl:=hs.elim a b
    exact ⟨ha.1.trans hb.1.symm,ha.2.trans hb.2.symm⟩

end PlanarArxiv.GroundStateBranches
