import UniqueReducedZeroFamilyAPI
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperUniqueReducedZeroOriginalFamily

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen LinearInverse ProjectionCell Geometric NonlinearFixedPoint
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ReducedC1 ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

namespace ActualC1ReducedFamily
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
  {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
  {k₀ k₁ ρ H Cg m η Ccorr C p:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}

/-- The literal normalized force of the internally constructed PDE family. -/
def normalizedForce (A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K)
    (t:Icc k₀ k₁×K) : Fin N→E :=
  (p^2/(canonicalOuterCoefficientU t.1*canonicalOuterCoefficientV t.1)) •
    (fun j=>nonlinearForce p ((t.1:ℝ)*p)
      (fun x=>(A.d t).sumU x+(A.a t).φ x)
      (fun x=>(A.d t).sumV x+(A.a t).ψ x) ((t.2:Fin N→E) j) (3*ρ))

/-- The ambient center representative with its genuine full derivative. -/
def ambientForce (A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K)
    (κ:Icc k₀ k₁) (β:Fin N→E) : Fin N→E :=
  fun j=>(canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ)⁻¹ •
    (p^2 • nonlinearForce p ((κ:ℝ)*p) (A.uf κ β) (A.vf κ β) (β j) (3*ρ))

theorem normalizedForce_eq_ambientForce
    (A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K)
    (κ:Icc k₀ k₁) (ξ:K) : A.normalizedForce (κ,ξ)=A.ambientForce κ ξ := by
  funext j
  change (p^2/(canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ)) •
    nonlinearForce p ((κ:ℝ)*p) (fun x=>(A.d (κ,ξ)).sumU x+(A.a (κ,ξ)).φ x)
      (fun x=>(A.d (κ,ξ)).sumV x+(A.a (κ,ξ)).ψ x) (ξ.val j) (3*ρ)=_
  rw [←A.hforce κ ξ j]
  simp only [ambientForce,div_eq_mul_inv,smul_smul,mul_comm]

theorem normalizedForce_continuous
    (A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K) :
    Continuous A.normalizedForce := A.joint_normalized_continuous

theorem ambientForce_contDiffAt
    (A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K)
    (κ:Icc k₀ k₁) {ξ:Fin N→E} (hξ:ξ∈K) :
    ContDiffAt ℝ 1 (A.ambientForce κ) ξ := A.normalized_C1 κ ξ hξ

theorem ambientForce_configurationC1Error
    (A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K)
    (κ:Icc k₀ k₁) :
    configurationC1Error K (A.ambientForce κ) (canonicalInteractionGradient hΩ hb hg)≤
      C*Real.log p/p := A.normalized_error κ

end ActualC1ReducedFamily
end PlanarArxiv.Construction
