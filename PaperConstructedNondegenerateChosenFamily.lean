import ConstructedNondegenerateMatrix
import ConstructedNondegenerateChosenFamily
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperContinuousDirichletRegularity
import PaperConstructedNondegenerateChosenC1
import PaperConstructedNondegenerateActualTangents
import ReducedForceLocalCongruence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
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

/-- Additional true tangent data attached to an already chosen family.
The original force and all its derivatives remain those of that same A. -/
structure NondegenerateActualFamily {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η Ccorr C p:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K)
    (G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ)) (hχ:ContDiff ℝ 2 χ) where
  Z:Icc k₀ k₁→(Fin N→E)→((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin N×Fin 2→ℝ)
  correction_eq:∀κ,∀ξ:K,Z κ ξ=(A.z (κ,ξ),A.c (κ,ξ))
  correction_C1:∀κ,ContDiffOn ℝ 1 (Z κ) (interior K)
  T:Icc k₀ k₁→(Fin N→E)→((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin N×Fin 2→ℝ)
  total_C1:∀κ,ContDiffOn ℝ 1 (T κ) (interior K)
  total_eq:∀κ,∀ξ:K,(∀x:closure Ω,
    (T κ ξ).1.1 x=(A.d (κ,ξ)).sumU x+(A.a (κ,ξ)).φ x ∧
    (T κ ξ).1.2 x=(A.d (κ,ξ)).sumV x+(A.a (κ,ξ)).ψ x) ∧ (T κ ξ).2=(A.a (κ,ξ)).c
  force_eq:∀κ,∀ξ:K,A.ambientForce κ ξ=fun j=>
    (canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ)⁻¹ •
      (p^2 • nonlinearForce p ((κ:ℝ)*p)
        (closedDatumExtension (T κ ξ).1.1) (closedDatumExtension (T κ ξ).1.2) (ξ.val j) (3*ρ))
  augmented_inverse:∀κ,∀ξ:K,
    letI :CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
    let d:=A.d (κ,ξ)
    let Q:=fun i=>closedContinuousDatum hb (d.testingWeight χ i)
      (translationTestingWeight_continuous hχ.continuous _ _ _).continuousOn
    (bcfAugmentedDerivative d.p (d.κ*d.p) d.hp d.hq G (closedIntegralCLM hΩ hb)
      Q ((d.closedU,d.closedV)+A.z (κ,ξ))).IsInvertible
  tangent:∀κ,∀ξ:K,(ξ:Fin N→E)∈interior K → (A.a (κ,ξ)).c=0 →∀v:Fin N→E,
    let DT:=fderiv ℝ (T κ) ξ v
    HasDerivAt (fun t:ℝ=>T κ (ξ+t • v)) DT 0 ∧
    (∀x∈closure Ω,
      HasDerivAt (fun t:ℝ=>closedDatumExtension (T κ (ξ+t • v)).1.1 x)
        (closedDatumExtension DT.1.1 x) 0 ∧
      HasDerivAt (fun t:ℝ=>closedDatumExtension (T κ (ξ+t • v)).1.2 x)
        (closedDatumExtension DT.1.2 x) 0) ∧
    EqOn (closedDatumExtension DT.1.1) (fun _=>0) (frontier Ω) ∧
    EqOn (closedDatumExtension DT.1.2) (fun _=>0) (frontier Ω) ∧
    IsH01Poisson Ω
      (fun x=>(A.d (κ,ξ)).p*(max ((A.d (κ,ξ)).sumV x+(A.a (κ,ξ)).ψ x) 0)^((A.d (κ,ξ)).p-1)*
        closedDatumExtension DT.1.2 x+∑i,DT.2 i*(A.d (κ,ξ)).testingWeight χ i x)
      (closedDatumExtension DT.1.1) ∧
    IsH01Poisson Ω
      (fun x=>((A.d (κ,ξ)).κ*(A.d (κ,ξ)).p)*
        (max ((A.d (κ,ξ)).sumU x+(A.a (κ,ξ)).φ x) 0)^((A.d (κ,ξ)).κ*(A.d (κ,ξ)).p-1)*
        closedDatumExtension DT.1.1 x+∑i,DT.2 i*(A.d (κ,ξ)).testingWeight χ i x)
      (closedDatumExtension DT.1.2)

/-- Every given actual reduced family acquires the tangent data above after
one uniform threshold. The family and its force are never reselected. -/
theorem chosen_reduced_family_nondegenerate_data {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ ρ H Cg m l u σ η Ccorr C:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2+σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCc:0<Ccorr)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0<σ) (hσ2:σ≤2) (hη:0<η) (hη1:η<1) (hηm : η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s|≤1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone : ∀ s, 0 ≤ s → s ≤ ρ → χ s = 1) (hcut : ∀ s, 3*ρ ≤ s → χ s = 0)
    (G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ)) (hG:ClosedDirichletGraph G) :
    ∃P:ℝ,0<P ∧∀p≥P,
    ∀A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K,
      Nonempty (NondegenerateActualFamily A G hχ) := by
  classical
  let :CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨P₀,hP₀,hZ⟩:=chosen_reduced_family_correction_contDiffOn hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm
    hρ hH hCg hCc hK hsub hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut
  obtain ⟨P₁,_hP₁,hT⟩:=actual_family_total_tangents (Cg:=Cg) (Cr:=Cg) (C:=Ccorr)
    hΩ hb hg hJ hk₀ hk hH hK hsub (hχ.of_le (by norm_num)) hnear
  obtain ⟨P₂,_hP₂,hinv⟩:=actual_preconditioned_augmented_inverse (M:=Ccorr)
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCg hK hinside hsep hσ hσ2 hη hη1
    (by linarith) hCc hχb hχ hnear hone hcut G hG
  refine ⟨max P₀ (max P₁ P₂),hP₀.trans_le (le_max_left _ _),?_⟩
  intro p hp A
  have hp₀:P₀≤p:=(le_max_left _ _).trans hp
  have hp₁:P₁≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hp₂:P₂≤p:=(le_max_right _ _).trans ((le_max_right _ _).trans hp)
  choose Z heZ hcZ using hZ p hp₀ A
  have hZactual (κ:Icc k₀ k₁) (ξ:K):Z κ ξ=
      ((closedContinuousDatum hb (A.a (κ,ξ)).φ (A.a (κ,ξ)).hφ.continuousOn,
      closedContinuousDatum hb (A.a (κ,ξ)).ψ (A.a (κ,ξ)).hψ.continuousOn),(A.a (κ,ξ)).c):=by
    rw [heZ]
    apply Prod.ext
    · apply Prod.ext
      · ext x
        change (A.z (κ,ξ)).1 x=(A.a (κ,ξ)).φ x
        rw [(A.ha (κ,ξ)).1,closedDatumExtension_apply _ x x.property]
      · ext x
        change (A.z (κ,ξ)).2 x=(A.a (κ,ξ)).ψ x
        rw [(A.ha (κ,ξ)).2.1,closedDatumExtension_apply _ x x.property]
    · exact (A.ha (κ,ξ)).2.2.symm
  choose T hcT heT htangent using fun κ=>hT p hp₁ A.d A.hdp A.hdk A.hdx
    (fun t=>(A.htube t).le) A.a κ (Z κ) (hZactual κ) (hcZ κ)
  refine ⟨{
    Z := Z
    correction_eq := heZ
    correction_C1 := hcZ
    T := T
    total_C1 := hcT
    total_eq := heT
    force_eq := ?_
    augmented_inverse := ?_
    tangent := htangent }⟩
  · intro κ ξ
    funext j
    change (canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ)⁻¹ •
      (p^2 • nonlinearForce p ((κ:ℝ)*p) (A.uf κ ξ) (A.vf κ ξ) (ξ.val j) (3*ρ))=_
    rw [A.hforce]
    congr 2
    apply nonlinearForce_congr_on_open hΩ
    · intro x hx
      rw [closedDatumExtension_apply _ x (subset_closure hx)]
      exact ((heT κ ξ).1 ⟨x,subset_closure hx⟩).1.symm
    · intro x hx
      rw [closedDatumExtension_apply _ x (subset_closure hx)]
      exact ((heT κ ξ).1 ⟨x,subset_closure hx⟩).2.symm
    · intro θ
      apply hinside ξ ξ.property j
      simp only [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        circleNormal_norm,mul_one,abs_of_pos (by positivity : (0:ℝ)<3*ρ)]
      linarith
  · intro κ ξ
    apply hinv (A.d (κ,ξ)) (by simpa only [A.hdp] using hp₂) (A.z (κ,ξ))
    have hs:‖(A.z (κ,ξ)).1‖+‖(A.z (κ,ξ)).2‖≤
        Ccorr*(Real.exp (-((A.d (κ,ξ)).p*concentrationRate (A.d (κ,ξ)).κ)))^η:=by
      have hh:=(A.a (κ,ξ)).small
      rw [(A.ha (κ,ξ)).1,(A.ha (κ,ξ)).2.1,closedDatum_starGauge_one hb,closedDatum_starGauge_one hb] at hh
      exact hh
    change max ‖(A.z (κ,ξ)).1‖ ‖(A.z (κ,ξ)).2‖≤_
    exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))).trans hs

end PlanarArxiv.Construction
