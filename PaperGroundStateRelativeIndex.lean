import PaperGroundStateSchurKernel
import PaperBasisIndex

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy
open ProjectedSchur PaperRelativeIndex

/-- Every actual finite-dimensional dense exhaustion of the H01 energy
space gives the same relative Morse index one for a nondegenerate
least-energy solution. No Galerkin or spectral hypothesis is imposed on
that solution. -/
theorem least_energy_galerkin_index (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) {p q:ℝ} (hp:2≤p) (hq:2≤q)
    (Z:Solution D p q) (hZ:IsLeastEnergy Z) (hker:ClassicalNondegenerate D Z)
    (U:ℕ→Submodule ℝ (Energy D.isOpen)) [∀n,FiniteDimensional ℝ (U n)]
    (hU:Monotone U) (hdense:⊤≤(⨆n,U n).topologicalClosure):
    ∀ᶠn in atTop,IsGreatest (negativeDimensions (fun z:U n×U n=>
      physicalHessian (weightV D Z hp) (weightU D Z hq) (z.1,z.2)))
      (Module.finrank ℝ (U n)+1):=by
  obtain ⟨d,hd,he⟩:=hessian_galerkin_relative_index U hU hdense
    (weightV D Z hp) (weightU D Z hq) (weights_compact D Z hp hq hg).1
    (weights_compact D Z hp hq hg).2 (weights_selfAdjoint D Z hp hq).1
    (weights_selfAdjoint D Z hp hq).2 (weights_nonnegative D Z hp hq).1
    (weights_nonnegative D Z hp hq).2 (actual_schur_kernel_zero D hg hp hq Z hker)
  have hone:IsGreatest (negativeDimensions (fun g:Energy D.isOpen=>inner ℝ
      (schur ((1/2:ℝ) • (weightV D Z hp+weightU D Z hq))
        ((1/2:ℝ) • (weightU D Z hq-weightV D Z hp)) g) g)) 1:=by
    rw[add_comm (weightV D Z hp) (weightU D Z hq)]
    exact least_energy_schur_index_one D hg hconn hp hq Z hZ
  have hd1:d=1:=hd.unique hone
  simpa only[hd1] using he

/-- For the first n vectors of any complete orthonormal energy basis,
including a Dirichlet eigenbasis, the physical index is eventually n+1.
Thus subtracting the negative reference dimension n gives exactly one. -/
theorem least_energy_basis_relative_index (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) {p q:ℝ} (hp:2≤p) (hq:2≤q)
    (Z:Solution D p q) (hZ:IsLeastEnergy Z) (hker:ClassicalNondegenerate D Z)
    (basis:HilbertBasis ℕ ℝ (Energy D.isOpen)):
    ∀ᶠn in atTop,IsGreatest (negativeDimensions
      (fun z:PublicHilbertExhaustion.U basis n×PublicHilbertExhaustion.U basis n=>
        physicalHessian (weightV D Z hp) (weightU D Z hq) (z.1,z.2))) (n+1):=by
  have hdense:⊤≤(⨆n,PublicHilbertExhaustion.U basis n).topologicalClosure:=by
    rw[PublicHilbertExhaustion.topologicalClosure_iSup_U]
  have he:=least_energy_galerkin_index D hg hconn hp hq Z hZ hker
    (PublicHilbertExhaustion.U basis) (PublicHilbertExhaustion.monotone_U basis) hdense
  filter_upwards [he] with n hn
  simpa only[PublicHilbertExhaustion.finrank_U] using hn

end PlanarArxiv.GroundStateEnergy
