import PaperGeneralKernelOriginalFamily
import PaperPhysicalKernelIdentification
import PaperConstructedNondegenerateActualConclusion
import ConstructedNondegenerateMatrix
import ConstructedNondegenerateActualConclusion
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperContinuousDirichletRegularity
import PaperConstructedNondegenerateActualMomentEquiv
import PaperConstructedNondegenerateMultiplierDerivative
import PaperConstructedNondegenerateActualKernel
import PaperConstructedNondegeneratePositiveSolution
import PaperConstructedNondegenerateConclusion
import UniqueReducedZeroTransportCutoff

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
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
  ConstructedNondegenerate Nondegenerate
local notation "E" => EuclideanSpace ℝ (Fin 2)


def ActualFullKernelAt {N:ℕ} {Ω:Set E} [CompactSpace (closure Ω)]
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω} {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η Ccorr C p:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K)
    (G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ)) {hχ:ContDiff ℝ 2 χ}
    (B:NondegenerateActualFamily A G hχ) (κ:Icc k₀ k₁) (ξ:K) : Prop :=
  ActualGeneralKernelAt A G B κ ξ ∧
  (A.ambientForce κ ξ=0 →
    let U:=fun x=>(A.d (κ,ξ)).sumU x+(A.a (κ,ξ)).φ x
    let V:=fun x=>(A.d (κ,ξ)).sumV x+(A.a (κ,ξ)).ψ x
    (∀x∈Ω,0 < U x ∧ 0 < V x) ∧
    (∀x∈Ω,-Laplacian.laplacian U x=(V x)^p ∧ -Laplacian.laplacian V x=(U x)^((κ:ℝ)*p)) ∧
    PhysicalKernelDescription p ((κ:ℝ)*p) U V
      (ContinuousLinearMap.id ℝ ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) -
        bcfDirichletCompactPart (A.d (κ,ξ)).p ((A.d (κ,ξ)).κ*(A.d (κ,ξ)).p)
          (A.d (κ,ξ)).hp (A.d (κ,ξ)).hq G (B.T κ ξ).1) ∧
    (Function.Injective (fderiv ℝ (A.ambientForce κ) ξ) →
      OriginalDirichletNondegenerate Ω p ((κ:ℝ)*p) U V))

theorem actual_family_full_kernel_equiv {N:ℕ} [NeZero N] {Ω:Set E} [CompactSpace (closure Ω)]
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) (hconn:IsPreconnected Ω)
    {k₀ k₁ m l u ρ H Cg σ η Ccorr C:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCc:0 < Ccorr)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχ01:∀s,χ s∈Icc (0:ℝ) 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχone:∀s,0 ≤ s→s ≤ ρ→χ s=1) (hχcut:∀s,2*ρ ≤ s→χ s=0) :
    ∃P:ℝ,0 < P ∧∀p≥P,
      ∀A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K,
      ∀G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ),
      IsCompactOperator G → ClosedDirichletGraph G →
      ∀B:NondegenerateActualFamily A G hχ,∀κ:Icc k₀ k₁,∀ξ:K,
      (ξ:Fin N→E)∈interior K → ActualFullKernelAt A G B κ ξ := by
  obtain ⟨PK,hPK,hKernel⟩:=actual_family_general_kernel_equiv (C:=C)
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCc hK hsub hinside hsep
    hσ hσ2 hη hη1 hηm hχ01 hχ hnear hχone hχcut
  obtain ⟨PN,_hPN,hNondeg⟩:=actual_family_full_nondegeneracy (C:=C)
    hΩ hb hg hholder hα₀ hα₀1 hconn hJ hk₀ hk hm hρ hH hCg hCc hK hsub hinside hsep
    hσ hσ2 hη hη1 hηm hχ01 hχ hnear hχone hχcut
  obtain ⟨PR,_hPR,hReverse⟩:=actual_multiplier_force_domination (m:=m) (C:=C)
    hΩ hb hg hk₀ hk hρ hH hCg (by linarith) hη hCc.le hinside hsep
    (hχ.of_le (by norm_num)) hnear hχ01 hχcut
  obtain ⟨PP,_hPP,hPos⟩:=chosen_C1_family_zero_multiplier_positive (m:=m) (C:=C)
    hconn hk₀ hk hρ hH hCg (by linarith) hη hCc hinside (hχ.of_le (by norm_num)) hnear
  let P:=max PK (max PN (max PR PP))
  refine ⟨P,hPK.trans_le (le_max_left _ _),?_⟩
  intro p hp A G hGc hG B κ ξ hξ
  have hpK:PK≤p:=(le_max_left _ _).trans hp
  have hpN:PN≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpR:PR≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hpP:PP≤p:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  refine ⟨hKernel p hpK A G hG B κ ξ hξ,?_⟩
  intro hF U V
  obtain ⟨D,_hD,hbound⟩:=hReverse p hpR κ
  have hcA:A.c (κ,ξ)=0:=by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [hF,norm_zero,mul_zero] using hbound A ξ
  have hc:(A.a (κ,ξ)).c=0:=((A.ha (κ,ξ)).2.2).trans hcA
  obtain ⟨_,_,hpositive,_,_,_,_,_,hPDE⟩:=hPos p hpP A (κ,ξ) (fun j=>congrFun hc j)
  have hp1:1 < p:=by simpa only [A.hdp] using (A.d (κ,ξ)).hp
  have hq1:1 < (κ:ℝ)*p:=by simpa only [A.hdp,A.hdk] using (A.d (κ,ξ)).hq
  refine ⟨hpositive,hPDE,?_,?_⟩
  · have hid:=physical_kernel_identification hΩ hb hg p ((κ:ℝ)*p) hp1 hq1 G hG
      (B.T κ ξ).1 U V (B.total_eq κ ξ).1
      (A.a (κ,ξ)).correctedU_C1.continuousOn (A.a (κ,ξ)).correctedV_C1.continuousOn
      ((A.a (κ,ξ)).correctedU_C1.mono subset_closure)
      ((A.a (κ,ξ)).correctedV_C1.mono subset_closure) hpositive
    simpa only [A.hdp,A.hdk] using hid
  · intro hinj
    exact (hNondeg p hpN A G hGc hG B κ ξ hξ hc hinj).1

end PlanarArxiv.Construction
