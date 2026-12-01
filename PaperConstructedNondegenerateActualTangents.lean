import ConstructedNondegenerateMatrix
import ConstructedNondegenerateActualTangents
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperContinuousDirichletRegularity
import ConstructedNondegenerateAmbientTangents
import PaperCorrectionActualFamilyCoefficients
import PaperCorrectionActualFixedPoint

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The ordinary physical tangents of the same actual corrected family solve
the original nonsymmetric linearized Dirichlet equations at each zero of its
own multipliers. Background and testing derivatives, fixed-domain equations,
and the vanishing boundary germ are all supplied by the actual family. -/
theorem actual_family_total_tangents {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg Cr m l u η C:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hH:0≤H)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    {χ:ℝ→ℝ} (hχ:ContDiff ℝ 1 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) :
    ∃P:ℝ,0<P ∧∀p≥P,
    ∀d:(Icc k₀ k₁×K)→ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,
    (∀t,(d t).p=p) → (∀t,(d t).κ=t.1) → (∀t,(d t).ξ=t.2) →
    (∀t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hg)
      (fun x y=>canonicalGreen hΩ hb hg (x,y)) t.2‖≤1) →
    ∀w:∀t,ActualNonlinearCorrection (d t) χ η C,∀κ:Icc k₀ k₁,
    ∀Z:(Fin N→E)→((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin N×Fin 2→ℝ),
    (∀ξ:K,Z ξ=((closedContinuousDatum hb (w (κ,ξ)).φ (w (κ,ξ)).hφ.continuousOn,
      closedContinuousDatum hb (w (κ,ξ)).ψ (w (κ,ξ)).hψ.continuousOn),(w (κ,ξ)).c)) →
    ContDiffOn ℝ 1 Z (interior K) →
    ∃T:(Fin N→E)→((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin N×Fin 2→ℝ),
      ContDiffOn ℝ 1 T (interior K) ∧
      (∀ξ:K,(∀x:closure Ω,
        (T ξ).1.1 x=(d (κ,ξ)).sumU x+(w (κ,ξ)).φ x ∧
        (T ξ).1.2 x=(d (κ,ξ)).sumV x+(w (κ,ξ)).ψ x) ∧ (T ξ).2=(w (κ,ξ)).c) ∧
      ∀ξ:K,(ξ:Fin N→E)∈interior K → (w (κ,ξ)).c=0 →∀v:Fin N→E,
      let DT:=fderiv ℝ T ξ v
      HasDerivAt (fun t:ℝ=>T (ξ+t • v)) DT 0 ∧
      (∀x∈closure Ω,
        HasDerivAt (fun t:ℝ=>closedDatumExtension (T (ξ+t • v)).1.1 x)
          (closedDatumExtension DT.1.1 x) 0 ∧
        HasDerivAt (fun t:ℝ=>closedDatumExtension (T (ξ+t • v)).1.2 x)
          (closedDatumExtension DT.1.2 x) 0) ∧
      EqOn (closedDatumExtension DT.1.1) (fun _=>0) (frontier Ω) ∧
      EqOn (closedDatumExtension DT.1.2) (fun _=>0) (frontier Ω) ∧
      IsH01Poisson Ω
        (fun x=>(d (κ,ξ)).p*(max ((d (κ,ξ)).sumV x+(w (κ,ξ)).ψ x) 0)^((d (κ,ξ)).p-1)*
          closedDatumExtension DT.1.2 x+∑i,DT.2 i*(d (κ,ξ)).testingWeight χ i x)
        (closedDatumExtension DT.1.1) ∧
      IsH01Poisson Ω
        (fun x=>((d (κ,ξ)).κ*(d (κ,ξ)).p)*
          (max ((d (κ,ξ)).sumU x+(w (κ,ξ)).φ x) 0)^((d (κ,ξ)).κ*(d (κ,ξ)).p-1)*
          closedDatumExtension DT.1.1 x+∑i,DT.2 i*(d (κ,ξ)).testingWeight χ i x)
        (closedDatumExtension DT.1.2) := by
  classical
  let :CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨G,_hcompact,hG⟩:=exists_compact_dirichlet_operator_graph hΩ hb hg
  obtain ⟨P,hP,hcoeff⟩:=actual_family_coefficients_contDiffOn hΩ hb hg hJ hk₀ hk hH
    hK hsub hχ hnear G hG
  refine ⟨P,hP,?_⟩
  intro p hp d hdp hdk hdx htube w κ Z hZ hZc
  obtain ⟨B,Q,FU,FV,hB,hQ,_hFU,_hFV,_hBG,he⟩:=hcoeff p hp d hdp hdk hdx htube κ
  let T:(Fin N→E)→((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin N×Fin 2→ℝ):=
    fun β=>(B β+(Z β).1,(Z β).2)
  have hTc:ContDiffOn ℝ 1 T (interior K):=(hB.add hZc.fst).prodMk hZc.snd
  have hTe (β:K):
      (∀x:closure Ω,(T β).1.1 x=(d (κ,β)).sumU x+(w (κ,β)).φ x ∧
        (T β).1.2 x=(d (κ,β)).sumV x+(w (κ,β)).ψ x) ∧ (T β).2=(w (κ,β)).c := by
    constructor
    · intro x
      dsimp only [T]
      rw [(he β).1,hZ β]
      exact ⟨rfl,rfl⟩
    · dsimp only [T]
      rw [hZ β]
  refine ⟨T,hTc,hTe,?_⟩
  intro ξ hξ hc0 v DT
  have hp1:1<p:=by simpa only [hdp] using (d (κ,ξ)).hp
  have hq1:1<(κ:ℝ)*p:=by simpa only [hdp,hdk] using (d (κ,ξ)).hq
  have hEq:∀ᶠβ in 𝓝 (ξ:Fin N→E),
      (T β).1.1=G (bcfPositivePower p hp1 (T β).1.2+bcfFiniteSource (Q β) (T β).2) ∧
      (T β).1.2=G (bcfPositivePower ((κ:ℝ)*p) hq1 (T β).1.1+bcfFiniteSource (Q β) (T β).2) := by
    filter_upwards [isOpen_interior.mem_nhds hξ] with β hβ
    let βK:K:=⟨β,interior_subset hβ⟩
    have hh:=actual_correction_augmented_zero (d (κ,βK)) (w (κ,βK)) G hG (Q β) ((he βK).2.1)
    have hz:bcfAugmentedMap p ((κ:ℝ)*p) hp1 hq1 G (closedIntegralCLM hΩ hb)
        (B β) (Q β) (T β)=0 := by
      dsimp only [T]
      rw [(he βK).1,hZ βK]
      simpa only [hdp,hdk] using hh
    exact ⟨sub_eq_zero.mp (congrArg (fun z=>z.1.1) hz),
      sub_eq_zero.mp (congrArg (fun z=>z.1.2) hz)⟩
  have hBoundary:∀ᶠβ in 𝓝 (ξ:Fin N→E),
      EqOn (closedDatumExtension (T β).1.1) (fun _=>0) (frontier Ω) ∧
      EqOn (closedDatumExtension (T β).1.2) (fun _=>0) (frontier Ω) := by
    filter_upwards [isOpen_interior.mem_nhds hξ] with β hβ
    let βK:K:=⟨β,interior_subset hβ⟩
    constructor
    · intro x hx
      rw [closedDatumExtension_apply _ x (frontier_subset_closure hx),(hTe βK).1 ⟨x,frontier_subset_closure hx⟩ |>.1]
      exact (w (κ,βK)).correctedU_zero hx
    · intro x hx
      rw [closedDatumExtension_apply _ x (frontier_subset_closure hx),(hTe βK).1 ⟨x,frontier_subset_closure hx⟩ |>.2]
      exact (w (κ,βK)).correctedV_zero hx
  obtain ⟨hDT,hPoint,hUzero,hVzero,hU,hV⟩:=ambient_total_tangent_at_zero_multiplier
    p ((κ:ℝ)*p) hp1 hq1 G hG T Q v
    ((hTc ξ hξ).contDiffAt (isOpen_interior.mem_nhds hξ))
    ((hQ ξ hξ).contDiffAt (isOpen_interior.mem_nhds hξ)) hEq hBoundary ((hTe ξ).2.trans hc0)
  refine ⟨hDT,hPoint,hUzero,hVzero,?_,?_⟩
  · apply isH01Poisson_source_congr hΩ hU
    intro x hx
    simp only [closedDatumExtension_apply _ x (subset_closure hx),(hTe ξ).1 ⟨x,subset_closure hx⟩ |>.2,
      (he ξ).2.1,hdp]
    rfl
  · apply isH01Poisson_source_congr hΩ hV
    intro x hx
    simp only [closedDatumExtension_apply _ x (subset_closure hx),(hTe ξ).1 ⟨x,subset_closure hx⟩ |>.1,
      (he ξ).2.1,hdp,hdk]
    rfl

end PlanarArxiv.Construction
