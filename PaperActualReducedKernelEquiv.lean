import PaperActualTangentKernelEquiv
import PaperActualReducedKernelIdentity
import PaperTangentKernelEquiv
import ConstructedNondegenerateMatrix
import ConstructedNondegenerateActualKernel
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperContinuousDirichletRegularity
import PaperConstructedNondegenerateFamilyAPI
import ConstructedNondegenerateBCFKernel

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ReducedC1 ReducedEquations Nondegenerate
local notation "E" => EuclideanSpace ℝ (Fin 2)

namespace NondegenerateActualFamily
variable {N:ℕ} {Ω:Set E} [CompactSpace (closure Ω)] {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
  {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
  {k₀ k₁ ρ H Cg m η Ccorr C p:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
  {A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K}
  {G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ)} {hχ:ContDiff ℝ 2 χ}
  (B:NondegenerateActualFamily A G hχ)

/-- Coordinate transport identifies the original reduced derivative kernel
with the physical bounded Dirichlet kernel, with no injectivity hypothesis. -/
theorem bcf_kernel_equiv_of_reduced_kernel (hG:ClosedDirichletGraph G)
    (κ:Icc k₀ k₁) (ξ:K) (hξ:(ξ:Fin N→E)∈interior K) (hc:(A.a (κ,ξ)).c=0)
    (J:(Fin N×Fin 2→ℝ)≃L[ℝ](Fin N→E))
    (E0:(Fin N×Fin 2→ℝ)≃L[ℝ](Fin N×Fin 2→ℝ))
    (hE:∀t,bcfFiniteMoment (closedIntegralCLM hΩ hb)
      (fun i=>closedContinuousDatum hb ((A.d (κ,ξ)).testingWeight χ i)
        (translationTestingWeight_continuous hχ.continuous _ _ _).continuousOn)
      (fderiv ℝ (B.T κ) ξ (J t)).1=E0 t)
    (hker:∀v:Fin N→E,
      fderiv ℝ (A.ambientForce κ) ξ v=0 ↔ (fderiv ℝ (B.T κ) ξ v).2=0) :
    let L := ContinuousLinearMap.id ℝ ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) -
      bcfDirichletCompactPart (A.d (κ,ξ)).p ((A.d (κ,ξ)).κ*(A.d (κ,ξ)).p)
        (A.d (κ,ξ)).hp (A.d (κ,ξ)).hq G (B.T κ ξ).1
    ∃ e : LinearMap.ker (fderiv ℝ (A.ambientForce κ) ξ).toLinearMap ≃L[ℝ]
        LinearMap.ker L.toLinearMap,
      ∀ v, (e v : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) =
        (fderiv ℝ (B.T κ) ξ (v : Fin N→E)).1 := by
  intro L
  let D : (Fin N×Fin 2→ℝ)→L[ℝ](Fin N×Fin 2→ℝ) :=
    (ContinuousLinearMap.snd ℝ ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (Fin N×Fin 2→ℝ)).comp
      ((fderiv ℝ (B.T κ) ξ).comp J.toContinuousLinearMap)
  let DF := fderiv ℝ (A.ambientForce κ) ξ
  have hmap : (LinearMap.ker DF.toLinearMap).map J.symm.toLinearEquiv.toLinearMap =
      LinearMap.ker D.toLinearMap := by
    ext t
    constructor
    · rintro ⟨v,hv,rfl⟩
      change (fderiv ℝ (B.T κ) ξ (J (J.symm v))).2=0
      rw [J.apply_symm_apply]
      exact (hker v).mp hv
    · intro ht
      refine ⟨J t,?_,J.symm_apply_apply t⟩
      exact (hker (J t)).mpr ht
  let eJ := J.symm.ofSubmodules (LinearMap.ker DF.toLinearMap) (LinearMap.ker D.toLinearMap) hmap
  obtain ⟨e,he⟩ := B.bcf_kernel_equiv_of_actual_moments hG κ ξ hξ hc J E0 hE
  refine ⟨eJ.trans e,?_⟩
  intro v
  change (e (eJ v) : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) = _
  rw [he]
  change (fderiv ℝ (B.T κ) ξ (J (J.symm (v : Fin N→E)))).1 = _
  rw [J.apply_symm_apply]

end NondegenerateActualFamily
end PlanarArxiv.Construction
