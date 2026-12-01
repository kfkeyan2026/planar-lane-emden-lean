import PaperGroundStatePhysicalConclusion

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary ProjectedSchur PaperRelativeIndex

/-- For every original nondegenerate positive solution, a proved physical
Q index transfers to the actual relative Hessian index on each dense
finite-dimensional energy exhaustion. -/
theorem actual_galerkin_relative_index (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {p q:ℝ} (hp:2≤p) (hq:2≤q) (Z:Solution D p q)
    (hker:ClassicalNondegenerate D Z) {d:ℕ}
    (hd:IsGreatest (negativeDimensions (physicalQ D Z hp hq)) d)
    (U:ℕ→Submodule ℝ (Energy D.isOpen)) [∀n,FiniteDimensional ℝ (U n)]
    (hU:Monotone U) (hdense:⊤≤(⨆n,U n).topologicalClosure):
    ∀ᶠn in atTop,IsGreatest (negativeDimensions (fun z:U n×U n=>
      physicalHessian (weightV D Z hp) (weightU D Z hq) (z.1,z.2)))
      (Module.finrank ℝ (U n)+d):=by
  obtain ⟨d',hd',he⟩:=hessian_galerkin_relative_index U hU hdense
    (weightV D Z hp) (weightU D Z hq) (weights_compact D Z hp hq hg).1
    (weights_compact D Z hp hq hg).2 (weights_selfAdjoint D Z hp hq).1
    (weights_selfAdjoint D Z hp hq).2 (weights_nonnegative D Z hp hq).1
    (weights_nonnegative D Z hp hq).2 (actual_schur_kernel_zero D hg hp hq Z hker)
  have hform:physicalQ D Z hp hq=fun x=>inner ℝ (groundStateSchur D Z hp hq x) x:=
    funext (physicalQ_eq_schur D Z hp hq)
  rw[hform] at hd
  have hdd:d'=d:=hd'.unique hd
  simpa only[hdd] using he

/-- The first n vectors of any complete energy Hilbert basis have actual
physical Hessian index n+d, so the reference-subtracted index equals d. -/
theorem actual_basis_relative_index (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {p q:ℝ} (hp:2≤p) (hq:2≤q) (Z:Solution D p q)
    (hker:ClassicalNondegenerate D Z) {d:ℕ}
    (hd:IsGreatest (negativeDimensions (physicalQ D Z hp hq)) d)
    (basis:HilbertBasis ℕ ℝ (Energy D.isOpen)):
    ∀ᶠn in atTop,IsGreatest (negativeDimensions
      (fun z:PublicHilbertExhaustion.U basis n×PublicHilbertExhaustion.U basis n=>
        physicalHessian (weightV D Z hp) (weightU D Z hq) (z.1,z.2))) (n+d):=by
  have hdense:⊤≤(⨆n,PublicHilbertExhaustion.U basis n).topologicalClosure:=by
    rw[PublicHilbertExhaustion.topologicalClosure_iSup_U]
  have he:=actual_galerkin_relative_index D hg hp hq Z hker hd
    (PublicHilbertExhaustion.U basis) (PublicHilbertExhaustion.monotone_U basis) hdense
  filter_upwards [he] with n hn
  simpa only[PublicHilbertExhaustion.finrank_U] using hn

end PlanarArxiv.GroundStateEnergy
