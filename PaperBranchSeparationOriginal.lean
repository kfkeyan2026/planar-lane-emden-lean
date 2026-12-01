import PaperIdentificationSelectedOriginal
import PaperBranchActualFamily
import PaperBranchVaryingRatio

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal
namespace PlanarArxiv.BranchSeparation
open PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy.Actual
open PlanarArxiv.BoundaryGeometry.HolderGeometry PlanarArxiv.Multicore
local notation "Plane" => PlanarPDE.Plane

variable {D:Domain} {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {N:ℕ} [NeZero N] {k₀ k₁:ℝ} {a:Fin N→Plane}

theorem SelectedPhysicalBranch.uniform_isolation (F:SelectedPhysicalBranch D hg k₀ k₁ a)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x) (hα:0<α) (hα1:α<1)
    (hconn:IsPreconnected D.region) (hk₀:0<k₀) {d:ℝ} (hd:d<1) :
    ∃Q:ℝ,F.P≤Q ∧ ∀p hp,Q≤p→∀(κ:Icc k₀ k₁) (Z:Solution D p ((κ:ℝ)*p)),
      min (componentDistance D Z.u (F.W p hp κ).u) (componentDistance D Z.v (F.W p hp κ).v)≤d →
        sameFields Z (F.W p hp κ) := by
  exact F.isolation_of_identification hholder hα hα1 hconn hk₀
    (PlanarArxiv.Multicore.selected_physical_branch_identifies F hholder hα hα1 hconn hk₀) hd

theorem SelectedPhysicalBranch.bounded_energy_distances (F:SelectedPhysicalBranch D hg k₀ k₁ a)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x) (hα:0<α) (hα1:α<1)
    (hconn:IsPreconnected D.region) (hk₀:0<k₀)
    (p:ℕ→ℝ) (hp:∀n,F.P≤p n) (hpt:Tendsto p atTop atTop) (κ:ℕ→Icc k₀ k₁)
    (Z:∀n,Solution D (p n) ((κ n:ℝ)*p n))
    (hE:∃B:ℝ,∀n,PlanarArxiv.P (p n) ((κ n:ℝ)*p n)*solutionEnergy (Z n)≤B)
    (hne:∀n,¬sameFields (Z n) (F.W (p n) (hp n) (κ n))) :
    Tendsto (fun n=>
      (componentDistance D (Z n).u (F.W (p n) (hp n) (κ n)).u-Real.exp (1/(1+(κ n:ℝ))),
       componentDistance D (Z n).v (F.W (p n) (hp n) (κ n)).v-Real.exp ((κ n:ℝ)/(1+(κ n:ℝ))))) atTop (𝓝 (0,0)) := by
  exact F.distances_of_identification hholder hα hα1 hconn hk₀
    (PlanarArxiv.Multicore.selected_physical_branch_identifies F hholder hα hα1 hconn hk₀) p hp hpt κ Z hE hne

end PlanarArxiv.BranchSeparation
