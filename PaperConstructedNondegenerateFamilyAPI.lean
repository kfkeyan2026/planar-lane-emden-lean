import ConstructedNondegenerateMatrix
import ConstructedNondegenerateFamilyAPI
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperContinuousDirichletRegularity
import PaperConstructedNondegenerateChosenFamily

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ReducedC1 ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

namespace NondegenerateActualFamily
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
  {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
  {k₀ k₁ ρ H Cg m η Ccorr C p:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
  {A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K}
  {G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ)} {hχ:ContDiff ℝ 2 χ}
  (B:NondegenerateActualFamily A G hχ)

/-- The total BCF tangent branch is the original background plus the same
chosen correction, as an equality of functions on the entire closure. -/
theorem total_pair_eq (κ:Icc k₀ k₁) (ξ:K) :
    (B.T κ ξ).1=((A.d (κ,ξ)).closedU,(A.d (κ,ξ)).closedV)+A.z (κ,ξ) := by
  apply Prod.ext
  · ext x
    change (B.T κ ξ).1.1 x=(A.d (κ,ξ)).sumU x+(A.z (κ,ξ)).1 x
    rw [((B.total_eq κ ξ).1 x).1,(A.ha (κ,ξ)).1]
    rw [closedDatumExtension_apply _ x x.property]
  · ext x
    change (B.T κ ξ).1.2 x=(A.d (κ,ξ)).sumV x+(A.z (κ,ξ)).2 x
    rw [((B.total_eq κ ξ).1 x).2,(A.ha (κ,ξ)).2.1]
    rw [closedDatumExtension_apply _ x x.property]

theorem multiplier_eq (κ:Icc k₀ k₁) (ξ:K) :
    (B.T κ ξ).2=(B.Z κ ξ).2 := by
  rw [(B.total_eq κ ξ).2,B.correction_eq,(A.ha (κ,ξ)).2.2]

/-- Interior membership supplies the genuine ambient neighbourhood on
which both multiplier representatives are identical. -/
theorem multiplier_germ (κ:Icc k₀ k₁) {ξ:Fin N→E} (hξ:ξ∈interior K) :
    (fun β=>(B.T κ β).2)=ᶠ[𝓝 ξ](fun β=>(B.Z κ β).2) := by
  filter_upwards [isOpen_interior.mem_nhds hξ] with β hβ
  exact B.multiplier_eq κ ⟨β,interior_subset hβ⟩

theorem multiplier_fderiv_eq (κ:Icc k₀ k₁) {ξ:Fin N→E} (hξ:ξ∈interior K) :
    fderiv ℝ (fun β=>(B.T κ β).2) ξ=fderiv ℝ (fun β=>(B.Z κ β).2) ξ :=
  (B.multiplier_germ κ hξ).fderiv_eq

/-- Any ambient representative of the literal original background gives
the same sum decomposition on a true neighbourhood of an interior center. -/
theorem total_pair_germ_of_background_eq (κ:Icc k₀ k₁) {ξ:Fin N→E}
    (hξ:ξ∈interior K)
    (W:(Fin N→E)→(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hW:∀β:K,W β=((A.d (κ,β)).closedU,(A.d (κ,β)).closedV)) :
    (fun β=>(B.T κ β).1)=ᶠ[𝓝 ξ](fun β=>W β+(B.Z κ β).1) := by
  filter_upwards [isOpen_interior.mem_nhds hξ] with β hβ
  let βK:K:=⟨β,interior_subset hβ⟩
  change (B.T κ βK).1=W βK+(B.Z κ βK).1
  rw [B.total_pair_eq,hW,B.correction_eq]

theorem total_pair_fderiv_eq_of_background_eq (κ:Icc k₀ k₁) {ξ:Fin N→E}
    (hξ:ξ∈interior K)
    (W:(Fin N→E)→(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hW:∀β:K,W β=((A.d (κ,β)).closedU,(A.d (κ,β)).closedV))
    (hWd:DifferentiableAt ℝ W ξ) :
    fderiv ℝ (fun β=>(B.T κ β).1) ξ=
      fderiv ℝ W ξ+fderiv ℝ (fun β=>(B.Z κ β).1) ξ := by
  rw [(B.total_pair_germ_of_background_eq κ hξ W hW).fderiv_eq]
  exact fderiv_add hWd
    (((B.correction_C1 κ).contDiffAt (isOpen_interior.mem_nhds hξ)).differentiableAt
      (by norm_num)).fst

/-- The normalized force formed directly from the same total BCF fields. -/
def totalForce (κ:Icc k₀ k₁) (ξ:Fin N→E) : Fin N→E := fun j=>
  (canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ)⁻¹ •
    (p^2 • nonlinearForce p ((κ:ℝ)*p)
      (closedDatumExtension (B.T κ ξ).1.1) (closedDatumExtension (B.T κ ξ).1.2) (ξ j) (3*ρ))

theorem force_germ (κ:Icc k₀ k₁) {ξ:Fin N→E} (hξ:ξ∈interior K) :
    A.ambientForce κ=ᶠ[𝓝 ξ]B.totalForce κ := by
  filter_upwards [isOpen_interior.mem_nhds hξ] with β hβ
  exact B.force_eq κ ⟨β,interior_subset hβ⟩

theorem force_fderiv_eq (κ:Icc k₀ k₁) {ξ:Fin N→E} (hξ:ξ∈interior K) :
    fderiv ℝ (A.ambientForce κ) ξ=fderiv ℝ (B.totalForce κ) ξ :=
  (B.force_germ κ hξ).fderiv_eq

theorem totalForce_contDiffAt (κ:Icc k₀ k₁) {ξ:Fin N→E} (hξ:ξ∈interior K) :
    ContDiffAt ℝ 1 (B.totalForce κ) ξ :=
  (A.ambientForce_contDiffAt κ (interior_subset hξ)).congr_of_eventuallyEq
    (B.force_germ κ hξ).symm

end NondegenerateActualFamily
end PlanarArxiv.Construction
