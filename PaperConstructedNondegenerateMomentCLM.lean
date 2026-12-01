import ConstructedNondegenerateMomentCLM
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperContinuousDirichletRegularity
import ConstructedNondegenerateNativeCoordinates
import PaperConstructedNondegenerateMomentInvertible

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ConstructedNondegenerate RadialPower.TransportCorrection RadialPower.Nondegenerate
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell Geometric
  ReducedEquations TransportCorrection Matching ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem nativeConfigurationCoordinates_single {N:ℕ} (ν:Fin N×Fin 2) :
    nativeConfigurationCoordinates N (Pi.single ν (1:ℝ))=
      configurationCoordinateDirection ν.1 ν.2 := by
  classical
  funext i
  ext k
  simp only [nativeConfigurationCoordinates_apply,configurationCoordinateDirection]
  by_cases hi:i=ν.1
  · subst i
    simp [Pi.single_apply,Prod.ext_iff,EuclideanSpace.basisFun_apply]
  · simp [hi,Prod.ext_iff]

theorem native_linear_map_matrix {ι:Type*} [Fintype ι] [DecidableEq ι]
    (L:(ι→ℝ)→L[ℝ](ι→ℝ)) (t:ι→ℝ) (μ:ι) :
    L t μ=∑ν,L (Pi.single ν 1) μ*t ν := by
  have ht:t=∑ν,t ν • Pi.single ν (1:ℝ):=by
    funext μ
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  conv_lhs => rw [ht]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro ν _
  ring

/-- Identification of the finite matrix with the literal moment operator
on the same ordinary tangent CLM. Extension values are used only on Omega. -/
theorem actual_moment_clm_of_coordinate_tangents {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m η Ca:ℝ}
    {K:Set (Fin N→E)} (d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K)
    {χ:ℝ→ℝ} (hχ:Continuous χ) (a:ActualNonlinearCorrection d χ η Ca)
    (D:(ν:Fin N×Fin 2)→ActualTransportDifferentialData d χ a ν.1 ν.2)
    (L:(Fin N→E)→L[ℝ]((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)))
    (hLU:∀ν,∀x∈Ω,closedDatumExtension (L (configurationCoordinateDirection ν.1 ν.2)).1 x=
      dataTangentU (D ν) x)
    (hLV:∀ν,∀x∈Ω,closedDatumExtension (L (configurationCoordinateDirection ν.1 ν.2)).2 x=
      dataTangentV (D ν) x) :
    let Q:=fun μ=>closedContinuousDatum hb (d.testingWeight χ μ)
      (translationTestingWeight_continuous hχ _ _ _).continuousOn
    ∀t μ,bcfFiniteMoment (closedIntegralCLM hΩ hb) Q (L (nativeConfigurationCoordinates N t)) μ=
      ∑ν,actualTangentMoment d χ (dataTangentU (D ν)) (dataTangentV (D ν)) μ.1 μ.2*t ν := by
  classical
  let :CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  intro Q t μ
  let M: (Fin N×Fin 2→ℝ)→L[ℝ](Fin N×Fin 2→ℝ):=
    (bcfFiniteMoment (closedIntegralCLM hΩ hb) Q).comp
      (L.comp (nativeConfigurationCoordinates N).toContinuousLinearMap)
  change M t μ=_
  rw [native_linear_map_matrix]
  apply Finset.sum_congr rfl
  intro ν _
  congr 1
  change bcfFiniteMoment (closedIntegralCLM hΩ hb) Q
    (L (nativeConfigurationCoordinates N (Pi.single ν 1))) μ=_
  rw [nativeConfigurationCoordinates_single,bcfFiniteMoment_apply,closedIntegralCLM_apply]
  unfold actualTangentMoment
  apply setIntegral_congr_fun hΩ.measurableSet
  intro x hx
  rw [closedDatumExtension_apply _ x (subset_closure hx)]
  change d.testingWeight χ μ x*((L (configurationCoordinateDirection ν.1 ν.2)).1 ⟨x,subset_closure hx⟩+
    (L (configurationCoordinateDirection ν.1 ν.2)).2 ⟨x,subset_closure hx⟩)=_
  rw [←closedDatumExtension_apply _ x (subset_closure hx),←closedDatumExtension_apply _ x (subset_closure hx)]
  rw [hLU ν x hx,hLV ν x hx]

end PlanarArxiv.Construction
