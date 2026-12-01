import PaperMorseActualPath
import PaperMorseActualRelativeIndex
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear ProjectedSchur

/-- A known index at one member of the same actual connected solution
family determines its physical Q index everywhere on that family. -/
theorem actual_connected_index_of_base (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {X:Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (p q:X→ℝ) (hp:∀t,2≤p t) (hq:∀t,2≤q t)
    (hpc:Continuous p) (hqc:Continuous q) (Z:∀t,Solution D (p t) (q t))
    (hU:Continuous (fun t=>closedContinuousDatum (D.compact.isBounded.subset subset_closure)
      (Z t).u (Z t).continuous_u))
    (hV:Continuous (fun t=>closedContinuousDatum (D.compact.isBounded.subset subset_closure)
      (Z t).v (Z t).continuous_v))
    (hker:∀t,ClassicalNondegenerate D (Z t)) (t0:X) {d:ℕ}
    (hd:IsGreatest (PaperRelativeIndex.negativeDimensions (physicalQ D (Z t0) (hp t0) (hq t0))) d):
    ∀t,IsGreatest (PaperRelativeIndex.negativeDimensions (physicalQ D (Z t) (hp t) (hq t))) d:=by
  obtain ⟨k,hk⟩:=actual_connected_schur_index D hg p q hp hq hpc hqc Z hU hV hker
  have he:k=d:=(hk t0).unique hd
  simpa only [he] using hk

/-- The same transported index is the actual relative Hessian index
for every complete energy basis, via its first n directions. -/
theorem actual_connected_basis_index_of_base (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {X:Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (p q:X→ℝ) (hp:∀t,2≤p t) (hq:∀t,2≤q t)
    (hpc:Continuous p) (hqc:Continuous q) (Z:∀t,Solution D (p t) (q t))
    (hU:Continuous (fun t=>closedContinuousDatum (D.compact.isBounded.subset subset_closure)
      (Z t).u (Z t).continuous_u))
    (hV:Continuous (fun t=>closedContinuousDatum (D.compact.isBounded.subset subset_closure)
      (Z t).v (Z t).continuous_v))
    (hker:∀t,ClassicalNondegenerate D (Z t)) (t0:X) {d:ℕ}
    (hd:IsGreatest (PaperRelativeIndex.negativeDimensions (physicalQ D (Z t0) (hp t0) (hq t0))) d)
    (basis:HilbertBasis ℕ ℝ (Energy D.isOpen)):
    ∀t,∀ᶠn in atTop,IsGreatest (PaperRelativeIndex.negativeDimensions
      (fun z:PublicHilbertExhaustion.U basis n×PublicHilbertExhaustion.U basis n=>
        physicalHessian (weightV D (Z t) (hp t)) (weightU D (Z t) (hq t)) (z.1,z.2))) (n+d):=by
  intro t
  exact actual_basis_relative_index D hg (hp t) (hq t) (Z t) (hker t)
    (actual_connected_index_of_base D hg p q hp hq hpc hqc Z hU hV hker t0 hd t) basis

end PlanarArxiv.GroundStateEnergy
