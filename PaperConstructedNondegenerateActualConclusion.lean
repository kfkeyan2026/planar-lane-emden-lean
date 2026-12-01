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

/-- Every given actual selected family has the original nonsymmetric
nondegeneracy conclusion above one uniform threshold. All tangent moment
and multiplier inverses are proved internally for that same family. -/
theorem actual_family_full_nondegeneracy {N:ℕ} [NeZero N] {Ω:Set E}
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
      ∀_B:NondegenerateActualFamily A G hχ,∀κ:Icc k₀ k₁,∀ξ:K,
      (ξ:Fin N→E)∈interior K → (A.a (κ,ξ)).c=0 →
      Function.Injective (fderiv ℝ (A.ambientForce κ) ξ) →
      let U:=fun x=>(A.d (κ,ξ)).sumU x+(A.a (κ,ξ)).φ x
      let V:=fun x=>(A.d (κ,ξ)).sumV x+(A.a (κ,ξ)).ψ x
      OriginalDirichletNondegenerate Ω p ((κ:ℝ)*p) U V ∧
      (∀x∈Ω,0<U x ∧0<V x) ∧
      (∀x∈Ω,-Laplacian.laplacian U x=(V x)^p ∧
        -Laplacian.laplacian V x=(U x)^((κ:ℝ)*p)) := by
  let :CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨ζ,hζ,hζabs,hone,hcut⟩:=exists_unique_zero_transport_cutoff hρ
  obtain ⟨PE,hPE,hE⟩:=actual_family_moment_equiv (C:=C) hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCc
    hK hsub hinside hsep hσ hσ2 hη hη1 hηm hχ01 hχ hnear hχone hχcut hζ hζabs hone hcut
  obtain ⟨PD,_hPD,hD⟩:=actual_multiplier_derivative_equiv (m:=m) (C:=C) hΩ hb hg hk₀ hk hρ hH hCg
    (by linarith) hη hCc.le hinside hsep hχ hnear hχ01 hχcut
  obtain ⟨PP,_hPP,hPos⟩:=chosen_C1_family_zero_multiplier_positive (m:=m) (C:=C)
    hconn hk₀ hk hρ hH hCg (by linarith) hη hCc hinside (hχ.of_le (by norm_num)) hnear
  let P:=max PE (max PD PP)
  refine ⟨P,hPE.trans_le (le_max_left _ _),?_⟩
  intro p hp A G hGc hG B κ ξ hξ hc hinj U V
  have hpE:PE ≤ p:=(le_max_left _ _).trans hp
  have hpD:PD ≤ p:=(le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpP:PP ≤ p:=(le_max_right _ _).trans ((le_max_right _ _).trans hp)
  obtain ⟨E0,hE0⟩:=hE p hpE A G B κ ξ hξ
  obtain ⟨D0,hD0⟩:=hD p hpD A G B κ ξ hξ hc hinj
  have hkernel:=B.bcf_kernel_zero_of_tangent_equivs hG κ ξ hξ hc
    (nativeConfigurationCoordinates N) E0 D0 hE0 (fun t=>(hD0 t).symm)
  have hp1:1<p:=by simpa only [A.hdp] using (A.d (κ,ξ)).hp
  have hq1:1<(κ:ℝ)*p:=by simpa only [A.hdp,A.hdk] using (A.d (κ,ξ)).hq
  have hkernel':∀w:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      w.1=G (bcfPowerCoefficient p hp1 (B.T κ ξ).1.2*w.2) →
      w.2=G (bcfPowerCoefficient ((κ:ℝ)*p) hq1 (B.T κ ξ).1.1*w.1) →w=0:=by
    simpa only [A.hdp,A.hdk] using hkernel
  obtain ⟨_hU2,_hV2,hpositive,_hnon,_hUz,_hVz,_hPU,_hPV,hPDE⟩:=
    hPos p hpP A (κ,ξ) (fun j=>congrFun hc j)
  have hPU:IsH01Poisson Ω (fun x=>(max (V x) 0)^p) U:=by
    simpa only [hc,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,A.hdp] using
      (A.a (κ,ξ)).poissonU
  have hPV:IsH01Poisson Ω (fun x=>(max (U x) 0)^((κ:ℝ)*p)) V:=by
    simpa only [hc,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,A.hdp,A.hdk] using
      (A.a (κ,ξ)).poissonV
  refine ⟨?_,hpositive,hPDE⟩
  exact physical_conclusion_of_bcf_kernel hΩ hb hg p ((κ:ℝ)*p) hp1 hq1 G hGc hG
    (B.T κ ξ).1 U V (B.total_eq κ ξ).1
    (A.a (κ,ξ)).correctedU_C1.continuousOn (A.a (κ,ξ)).correctedV_C1.continuousOn
    ((A.a (κ,ξ)).correctedU_C1.mono subset_closure)
    ((A.a (κ,ξ)).correctedV_C1.mono subset_closure) hpositive hPU hPV hkernel'

end PlanarArxiv.Construction
