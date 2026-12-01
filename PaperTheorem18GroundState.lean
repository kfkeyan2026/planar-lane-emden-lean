import PaperGroundStateRelativeIndex

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter ContinuousLinearMap
open scoped Topology
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy
open ProjectedSchur PaperRelativeIndex

/-- The actual energy Riesz realization of the physical Schur form. -/
def groundStateSchur (D:Domain) {p q:ℝ} (Z:Solution D p q) (hp:2≤p) (hq:2≤q):
    Energy D.isOpen→L[ℝ]Energy D.isOpen:=
  schur ((1/2:ℝ) • (weightV D Z hp+weightU D Z hq))
    ((1/2:ℝ) • (weightU D Z hq-weightV D Z hp))

/-- Theorem 1.8(i): negative index one for the actual least-energy
solution, including possible degeneracy; under original classical
nondegeneracy every complete orthonormal energy Galerkin basis has
physical index n+1 eventually. The actual Hessian integral identity is
`physical_hessian_integral`. Part (ii) is not asserted here. -/
theorem theorem_1_8_i (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) {p q:ℝ} (hp:2≤p) (hq:2≤q)
    (Z:Solution D p q) (hZ:IsLeastEnergy Z):
    IsGreatest (negativeDimensions (fun g:Energy D.isOpen=>
      inner ℝ (groundStateSchur D Z hp hq g) g)) 1 ∧
    (ClassicalNondegenerate D Z→∀basis:HilbertBasis ℕ ℝ (Energy D.isOpen),
      ∀ᶠn in atTop,IsGreatest (negativeDimensions
        (fun z:PublicHilbertExhaustion.U basis n×PublicHilbertExhaustion.U basis n=>
          physicalHessian (weightV D Z hp) (weightU D Z hq) (z.1,z.2))) (n+1)):=by
  constructor
  · unfold groundStateSchur
    rw[add_comm (weightV D Z hp) (weightU D Z hq)]
    exact least_energy_schur_index_one D hg hconn hp hq Z hZ
  · intro hker basis
    exact least_energy_basis_relative_index D hg hconn hp hq Z hZ hker basis

end PlanarArxiv.GroundStateEnergy
