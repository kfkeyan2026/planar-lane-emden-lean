import PaperIdentificationSelectedOriginal
import PaperGroundBranchUniformClassification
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

theorem ground_state_branch_classification (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1) (hconn:IsPreconnected D.region) {k₀ k₁:ℝ} (hk₀:0<k₀) (hk:k₀≤k₁)
    (hnd:∀x∈robinMinima D hg,∃L:Plane≃L[ℝ]Plane,HasFDerivAt
      (gradient (Construction.canonicalRobin D.isOpen (D.compact.isBounded.subset subset_closure) hg))
      L.toContinuousLinearMap x) :
    (robinMinima D hg).Finite ∧ (robinMinima D hg).Nonempty ∧
    ∃G:(a:robinMinima D hg)→SelectedPhysicalBranch D hg k₀ k₁ (fun _:Fin 1=>a.val),
    ∃Q:ℝ,∃hP:∀a,(G a).P≤Q,∀ p (hp:Q≤p) (κ:Icc k₀ k₁),
      let W:=fun a=>(G a).W p ((hP a).trans hp) κ
      (∃a,solutionEnergy (W a)=minimumEnergy D p ((κ:ℝ)*p)) ∧
      (∀Z:Solution D p ((κ:ℝ)*p),IsLeastEnergy Z ↔
        ∃a,sameFields Z (W a) ∧ IsLeast (range (fun b=>solutionEnergy (W b))) (solutionEnergy (W a))) ∧
      (∃hp₂:2≤p,∃hq₂:2≤(κ:ℝ)*p,∀Z:Solution D p ((κ:ℝ)*p),IsLeastEnergy Z →
        ClassicalNondegenerate D Z ∧ HasRelativeIndexOne D Z hp₂ hq₂) ∧
      (Subsingleton (robinMinima D hg) → ∀ U V:Solution D p ((κ:ℝ)*p),
        IsLeastEnergy U → IsLeastEnergy V → sameFields U V) := by
  obtain ⟨hf,hn,⟨G⟩⟩:=ground_state_families_exist D hg hholder hα hα1 hconn hk₀ hk hnd
  exact ⟨hf,hn,G,uniform_ground_state_classification D hg hconn hk₀ hf G
    (fun a=>Multicore.selected_physical_branch_identifies (G a) hholder hα hα1 hconn hk₀)⟩

end PlanarArxiv.GroundStateBranches
