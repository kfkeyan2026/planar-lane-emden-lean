import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import PaperReducedFamilyForceData
import PaperNonlinearSameBranchBackground
import PaperSameBranchWeightContinuity
import PaperDirichletC1Stability

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The entire same corrected pair has genuine C1 parameter continuity,
derived directly from its actual Dirichlet equations and continuous sources. -/
theorem actual_reduced_family_corrected_C1 {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg m l u η M Cc:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hH:0 ≤ H) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N Ω) {χ:ℝ→ℝ} (hχ:Continuous χ) :
    ∃P:ℝ,0 < P ∧ ∀p:ℝ,P ≤ p→
      ∀a:ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,
      (∀t,ContDiffOn ℝ 1 (a.correctedU t) (closure Ω) ∧
        ContDiffOn ℝ 1 (a.correctedV t) (closure Ω)) ∧
      ∀t₀:Icc k₀ k₁ × K,∀ε>0,∀ᶠt in 𝓝 t₀,∀x∈closure Ω,
        |a.correctedU t x-a.correctedU t₀ x|+
        ‖fderivWithin ℝ (a.correctedU t) (closure Ω) x-fderivWithin ℝ (a.correctedU t₀) (closure Ω) x‖+
        (|a.correctedV t x-a.correctedV t₀ x|+
        ‖fderivWithin ℝ (a.correctedV t) (closure Ω) x-fderivWithin ℝ (a.correctedV t₀) (closure Ω) x‖)<ε := by
  classical
  let : CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨P₀,hP₀,hBack⟩:=actual_same_branch_background_continuous
    (ρ:=ρ) (Cg:=Cg) (Cr:=Cg) hΩ hb hgraph hJ hk₀ hk hH hK hsub
  obtain ⟨P₁,hP₁,hWeights⟩:=actual_same_branch_weights_continuous hΩ hb hgraph hJ hk₀ hk hK hsub hχ
  refine ⟨P₀+P₁,by positivity,?_⟩
  intro p hp a
  let T:=Icc k₀ k₁ × K
  obtain ⟨hBU,hBV,_hBR⟩:=hBack p (by linarith) a.d a.hdp a.hdk a.hdx (fun t=>(a.htube t).le)
  have hmatch (t:T):matchingSystem p t.1 (canonicalRobin hΩ hb hgraph)
      (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2 (a.d t).z=0:=by
    simpa only [a.hdp,a.hdk,a.hdx] using (a.d t).hmatch
  obtain ⟨Q,hQc,hQe⟩:=hWeights p (by linarith) (fun t=>(a.d t).z) hmatch (fun t=>(a.htube t).le)
  have hQeq (t:T) (j:Fin N×Fin 2) (x:closure Ω):Q t j x=(a.d t).testingWeight χ j x:=by
    simpa only [ActualLinearBackground.testingWeight,a.hdp,a.hdk,a.hdx] using hQe t j x
  let U:=fun t:T=>(a.d t).closedU+(a.z t).1
  let V:=fun t:T=>(a.d t).closedV+(a.z t).2
  have hUc:Continuous U:=hBU.add a.zContinuous.fst
  have hVc:Continuous V:=hBV.add a.zContinuous.snd
  have hUe (t:T) (x:closure Ω):U t x=a.correctedU t x:=by
    change (a.d t).sumU x+(a.z t).1 x=(a.d t).sumU x+closedDatumExtension (a.z t).1 x
    rw [closedDatumExtension_apply _ x x.property]
  have hVe (t:T) (x:closure Ω):V t x=a.correctedV t x:=by
    change (a.d t).sumV x+(a.z t).2 x=(a.d t).sumV x+closedDatumExtension (a.z t).2 x
    rw [closedDatumExtension_apply _ x x.property]
  have hpp (t:T):0 < p:=by rw [←a.hdp t]; linarith [(a.d t).hp]
  have hpq (t:T):0 < (t.1:ℝ)*p:=by rw [←a.hdp t,←a.hdk t]; linarith [(a.d t).hq]
  let FU:=fun t:T=>BoundedContinuousFunction.mkOfCompact
    (⟨fun x:closure Ω=>(max (V t x) 0)^p,
      ((V t).continuous.max continuous_const).rpow_const (fun _=>Or.inr (hpp t).le)⟩:C(closure Ω,ℝ))+
      finiteClosedSource (Q t) (a.c t)
  let FV:=fun t:T=>BoundedContinuousFunction.mkOfCompact
    (⟨fun x:closure Ω=>(max (U t x) 0)^((t.1:ℝ)*p),
      ((U t).continuous.max continuous_const).rpow_const (fun _=>Or.inr (hpq t).le)⟩:C(closure Ω,ℝ))+
      finiteClosedSource (Q t) (a.c t)
  have hQsource:Continuous (fun t:T=>finiteClosedSource (Q t) (a.c t)):=by
    rw [continuous_iff_continuousAt]
    intro t
    exact (finiteClosedSource_continuousAt (fun j=>(hQc j).continuousAt)).clm_apply a.cContinuous.continuousAt
  have hFU:Continuous FU:=by
    apply Continuous.add _ hQsource
    apply closed_family_continuous
    change Continuous (fun z:T×closure Ω=>(max (V z.1 z.2) 0)^p)
    exact (((hVc.comp continuous_fst).eval continuous_snd).max continuous_const).rpow_const
      (fun z=>Or.inr (hpp z.1).le)
  have hFV:Continuous FV:=by
    apply Continuous.add _ hQsource
    apply closed_family_continuous
    change Continuous (fun z:T×closure Ω=>(max (U z.1 z.2) 0)^((z.1.1:ℝ)*p))
    exact (((hUc.comp continuous_fst).eval continuous_snd).max continuous_const).rpow
      (((continuous_subtype_val.comp continuous_fst).comp continuous_fst).mul continuous_const)
      (fun z=>Or.inr (hpq z.1))
  have hPU (t:T):IsH01Poisson Ω (closedDatumExtension (FU t)) (a.correctedU t):=by
    apply isH01Poisson_source_congr hΩ (a.toCorrection hχ t).poissonU
    intro x hx
    simp only [closedDatumExtension_apply _ x (subset_closure hx),FU,
      BoundedContinuousFunction.add_apply,BoundedContinuousFunction.mkOfCompact_apply,ContinuousMap.coe_mk,
      finiteClosedSource_apply,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,smul_eq_mul]
    rw [hVe t ⟨x,subset_closure hx⟩]
    simp only [hQeq,a.hdp,ActualReducedFamily.toCorrection,closedSolutionCorrection,
      ActualReducedFamily.correctedV]
  have hPV (t:T):IsH01Poisson Ω (closedDatumExtension (FV t)) (a.correctedV t):=by
    apply isH01Poisson_source_congr hΩ (a.toCorrection hχ t).poissonV
    intro x hx
    simp only [closedDatumExtension_apply _ x (subset_closure hx),FV,
      BoundedContinuousFunction.add_apply,BoundedContinuousFunction.mkOfCompact_apply,ContinuousMap.coe_mk,
      finiteClosedSource_apply,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,smul_eq_mul]
    rw [hUe t ⟨x,subset_closure hx⟩]
    simp only [hQeq,a.hdp,a.hdk,ActualReducedFamily.toCorrection,closedSolutionCorrection,
      ActualReducedFamily.correctedU]
  have hu (t:T):ContDiffOn ℝ 1 (a.correctedU t) (closure Ω):=(a.toCorrection hχ t).correctedU_C1
  have hv (t:T):ContDiffOn ℝ 1 (a.correctedV t) (closure Ω):=(a.toCorrection hχ t).correctedV_C1
  refine ⟨fun t=>⟨hu t,hv t⟩,?_⟩
  intro t₀ ε hε
  have h1:=(closed_dirichlet_family_C1_continuousAt hΩ hb hgraph FU a.correctedU hPU
    (fun t=>(hu t).continuousOn) (t₀:=t₀) hFU.continuousAt).2 (ε/2) (half_pos hε)
  have h2:=(closed_dirichlet_family_C1_continuousAt hΩ hb hgraph FV a.correctedV hPV
    (fun t=>(hv t).continuousOn) (t₀:=t₀) hFV.continuousAt).2 (ε/2) (half_pos hε)
  filter_upwards [h1,h2] with t ht ht'
  intro x hx
  linarith [ht x hx,ht' x hx]

end PlanarArxiv.Construction
