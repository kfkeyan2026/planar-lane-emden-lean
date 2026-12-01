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

/-- The actual ordinary physical tangent equations, actual augmented inverse,
and the two finite tangent equivalences exclude the original BCF kernel.
All fields and derivatives here belong to the same given reduced family. -/
theorem bcf_kernel_zero_of_tangent_equivs (hG:ClosedDirichletGraph G)
    (κ:Icc k₀ k₁) (ξ:K) (hξ:(ξ:Fin N→E)∈interior K) (hc:(A.a (κ,ξ)).c=0)
    (J:(Fin N×Fin 2→ℝ)≃L[ℝ](Fin N→E))
    (E0 D0:(Fin N×Fin 2→ℝ)≃L[ℝ](Fin N×Fin 2→ℝ))
    (hE:∀t,bcfFiniteMoment (closedIntegralCLM hΩ hb)
      (fun i=>closedContinuousDatum hb ((A.d (κ,ξ)).testingWeight χ i)
        (translationTestingWeight_continuous hχ.continuous _ _ _).continuousOn)
      (fderiv ℝ (B.T κ) ξ (J t)).1=E0 t)
    (hD:∀t,(fderiv ℝ (B.T κ) ξ (J t)).2=D0 t) :
    ∀w:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      w.1=G (bcfPowerCoefficient (A.d (κ,ξ)).p (A.d (κ,ξ)).hp (B.T κ ξ).1.2*w.2) →
      w.2=G (bcfPowerCoefficient ((A.d (κ,ξ)).κ*(A.d (κ,ξ)).p) (A.d (κ,ξ)).hq
        (B.T κ ξ).1.1*w.1) → w=0 := by
  let d:=A.d (κ,ξ)
  let Q:=fun i=>closedContinuousDatum hb (d.testingWeight χ i)
    (translationTestingWeight_continuous hχ.continuous _ _ _).continuousOn
  let T: (Fin N×Fin 2→ℝ)→L[ℝ]((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)):=
    (ContinuousLinearMap.fst ℝ _ (Fin N×Fin 2→ℝ)).comp
      ((fderiv ℝ (B.T κ) ξ).comp J.toContinuousLinearMap)
  obtain ⟨e,he⟩:=B.augmented_inverse κ ξ
  have he':∀z,e z=bcfAugmentedDerivative d.p (d.κ*d.p) d.hp d.hq G
      (closedIntegralCLM hΩ hb) Q (B.T κ ξ).1 z:=by
    intro z
    rw [B.total_pair_eq]
    exact congrArg (fun L=>L z) he
  apply bcf_original_kernel_zero_from_tangents d.p (d.κ*d.p) d.hp d.hq G
    (closedIntegralCLM hΩ hb) Q (B.T κ ξ).1 e he' T E0 D0 hE
  intro t
  have ht:=B.tangent κ ξ hξ hc (J t)
  have hu:(T t).1=G (bcfPowerCoefficient d.p d.hp (B.T κ ξ).1.2*(T t).2+bcfFiniteSource Q (D0 t)):=by
    ext x
    rw [←closedDatumExtension_apply (T t).1 x x.property]
    apply (hG _ _ _ ?_ (closedDatumExtension (T t).1).continuous.continuousOn).mpr ht.2.2.2.2.1 x
    intro y hy
    simp only [BoundedContinuousFunction.add_apply,BoundedContinuousFunction.mul_apply,
      bcfPowerCoefficient_apply,bcfFiniteSource_apply,BoundedContinuousFunction.sum_apply,
      BoundedContinuousFunction.smul_apply,smul_eq_mul,
      closedDatumExtension_apply _ y (subset_closure hy)]
    rw [((B.total_eq κ ξ).1 ⟨y,subset_closure hy⟩).2]
    change d.p*(max (d.sumV y+(A.a (κ,ξ)).ψ y) 0)^(d.p-1)*
      (fderiv ℝ (B.T κ) ξ (J t)).1.2 ⟨y,subset_closure hy⟩+
      ∑i,(fderiv ℝ (B.T κ) ξ (J t)).2 i*d.testingWeight χ i y=_
    rw [hD]
    rfl
  have hv:(T t).2=G (bcfPowerCoefficient (d.κ*d.p) d.hq (B.T κ ξ).1.1*(T t).1+bcfFiniteSource Q (D0 t)):=by
    ext x
    rw [←closedDatumExtension_apply (T t).2 x x.property]
    apply (hG _ _ _ ?_ (closedDatumExtension (T t).2).continuous.continuousOn).mpr ht.2.2.2.2.2 x
    intro y hy
    simp only [BoundedContinuousFunction.add_apply,BoundedContinuousFunction.mul_apply,
      bcfPowerCoefficient_apply,bcfFiniteSource_apply,BoundedContinuousFunction.sum_apply,
      BoundedContinuousFunction.smul_apply,smul_eq_mul,
      closedDatumExtension_apply _ y (subset_closure hy)]
    rw [((B.total_eq κ ξ).1 ⟨y,subset_closure hy⟩).1]
    change (d.κ*d.p)*(max (d.sumU y+(A.a (κ,ξ)).φ y) 0)^(d.κ*d.p-1)*
      (fderiv ℝ (B.T κ) ξ (J t)).1.1 ⟨y,subset_closure hy⟩+
      ∑i,(fderiv ℝ (B.T κ) ξ (J t)).2 i*d.testingWeight χ i y=_
    rw [hD]
    rfl
  apply Prod.ext
  · change (T t).1-G (bcfPowerCoefficient d.p d.hp (B.T κ ξ).1.2*(T t).2)=G (bcfFiniteSource Q (D0 t))
    rw [hu,map_add]
    abel
  · change (T t).2-G (bcfPowerCoefficient (d.κ*d.p) d.hq (B.T κ ξ).1.1*(T t).1)=G (bcfFiniteSource Q (D0 t))
    rw [hv,map_add]
    abel

end NondegenerateActualFamily
end PlanarArxiv.Construction
