import PaperAnnulusShellIdentification
import PaperAnnulusPhysicalKernel
import PaperAnnulusShellClassification

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
open PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual PlanarArxiv.Concentration
open PlanarArxiv.BranchSeparation PlanarArxiv.GroundStateBranches
variable {r b k₀ k₁:ℝ} {hr:0<r} {hrb:r<b}
    {hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x}

theorem annular_low_energy_orbit (hk₀:0<k₀) (hk:k₀≤k₁) {η:ℝ} (hη:0<η) (hη₁:η<1):
    ∃S:ShellBranch hr hrb hg k₀ k₁,
    let D:=annulusDomain r b hr hrb
    ∃T:ℝ,S.threshold ≤ T ∧ ∀p≥T,∀κ:Icc k₀ k₁,
      ∃Z₀:Solution D p ((κ:ℝ)*p),IsLeastEnergy Z₀ ∧
        ∀Z:Solution D p ((κ:ℝ)*p),
          (solutionEnergy Z ≤ (2-η)*minimumEnergy D p ((κ:ℝ)*p) ↔
            ∃θ:ℝ,sameFields Z (AnnulusNonuniqueness.rotated (annulus_rotation r b) Z₀ θ)) ∧
          (solutionEnergy Z ≤ (2-η)*minimumEnergy D p ((κ:ℝ)*p) ↔ IsLeastEnergy Z) ∧
          (solutionEnergy Z ≤ (2-η)*minimumEnergy D p ((κ:ℝ)*p) → RotationKernel Z):=by
  obtain ⟨S,hχ⟩:=shell_branch_exists_with_cutoff hr hrb hg hk₀ hk
  exact ⟨S,S.low_energy_classification hk₀ hη hη₁ (S.identifies hχ hk₀)⟩

end PlanarArxiv.AnnularGreen
