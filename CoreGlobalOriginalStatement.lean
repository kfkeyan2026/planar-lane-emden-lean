import CoreGlobalActualEstimate
import UniqueReducedZeroOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.CoreGlobal
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionCell ProjectionWeak TransportCorrection ReducedEquations
  ProjectionBoundaryRegularity.ClassicalBridge LinearBarrier
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original core-to-global estimate on the same actual matching family.
The constants precede p, kappa, the reference center and the positive solution.
The estimate holds throughout the closed construction neighborhood, hence
in every fixed smaller O0 from the manuscript. -/
def OriginalCoreGlobalSupply {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (k₀ k₁ m η : ℝ) (ξstar : Fin N → E) : Prop :=
  ∃R ρ : ℝ,∃χ : ℝ → ℝ,∃H Cg P₀ Ccorr Cforce : ℝ,
    0 < R ∧ 0 < ρ ∧ 0 ≤ H ∧ 0 < Cg ∧ 0 < P₀ ∧ 0 < Ccorr ∧ 0 < Cforce ∧
    IsCompact (closedBall ξstar R) ∧ Convex ℝ (closedBall ξstar R) ∧
    closedBall ξstar R⊆admissibleConfigurations N Ω ∧
    ContDiff ℝ ∞ χ ∧ (∀s,χ s∈Icc (0 : ℝ) 1) ∧
    (∀s,0 ≤ s → s ≤ ρ → χ s=1) ∧ (∀s,2*ρ ≤ s → χ s=0) ∧
    (∀ξ∈closedBall ξstar R,∀i,ball (ξ i) (4*ρ)⊆Ω) ∧
    (∀ξ∈closedBall ξstar R,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
    ∃A : (p : ℝ) → P₀ ≤ p → ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg
      m η Ccorr Cforce p χ (closedBall ξstar R),
      ∀C₀ : ℝ,0 < C₀ → ∃R₀ C P : ℝ,1 < R₀ ∧ 0 < C ∧ P₀ ≤ P ∧ 0 < P ∧
      ∀p (hp₀ : P₀ ≤ p),P ≤ p → ∀κ : Icc k₀ k₁,∀ξ₀ : closedBall ξstar R,
      let d := (A p hp₀).d (κ,ξ₀)
      ∀z : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀U V : E → ℝ,
      (∀x : closure Ω,z.1 x=U x ∧ z.2 x=V x) →
      ContDiffOn ℝ 2 U Ω → ContDiffOn ℝ 2 V Ω →
      ContinuousOn U (closure Ω) → ContinuousOn V (closure Ω) →
      EqOn U (fun _=>0) (frontier Ω) → EqOn V (fun _=>0) (frontier Ω) →
      (∀x∈Ω,0 < U x ∧ 0 < V x) →
      (∀x∈Ω,-Laplacian.laplacian U x=(V x)^p ∧
        -Laplacian.laplacian V x=(U x)^((κ : ℝ)*p)) →
      ‖z.1-d.closedU‖+‖z.2-d.closedV‖ ≤ C₀/p →
      ‖z.1-d.closedU‖+‖z.2-d.closedV‖ ≤
        C*(corePairNorm R₀
          (fun i=>Real.exp (-(p*concentrationRate κ+(d.z i).1))) (ξ₀ : Fin N → E)
          (fun x=>U x-d.sumU x) (fun x=>V x-d.sumV x)+
          (Real.exp (-(p*concentrationRate κ)))^η/p)

/-- Full original lemma with the fixed decay parameters exposed. No moment
condition, potential majorant, residual estimate or comparison is assumed. -/
theorem original_core_to_global_with_parameters {N : ℕ} [NeZero N] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u σ η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hσ : 0 < σ) (hσ2 : σ ≤ 2)
    (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {ξstar : Fin N → E} (ha : ξstar∈admissibleConfigurations N Ω)
    (L : (Fin N → E)≃L[ℝ](Fin N → E))
    (hHess : HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit : canonicalInteractionGradient hΩ hb hg ξstar=0) :
    OriginalCoreGlobalSupply hΩ hb hg k₀ k₁ m η ξstar := by
  obtain ⟨R,ρ,χ,H,Cg,P₀,Ccorr,Cforce,_D,hR,hρ,hH,hCg,hP₀,hCc,hCf,_hD,hK,hConv,hsub,
    hχinf,_hχb,hχone,hχcut,hχ01,_hnear,hinside,hsep,A,_hopen,_hballconv,_hstar,_hA⟩ :=
    actual_original_unique_reduced_zero_with_parameters hΩ hb hg hJ hk₀ hk hm hσ hσ2
      hη hη1 hηm ha L hHess hcrit
  refine ⟨R,ρ,χ,H,Cg,P₀,Ccorr,Cforce,hR,hρ,hH,hCg,hP₀,hCc,hCf,hK,hConv,hsub,
    hχinf,hχ01,hχone,hχcut,hinside,hsep,A,?_⟩
  intro C₀ hC₀
  obtain ⟨R₀,C,PE,hR₀,hC,_hPE,hEstimate⟩ := actual_core_to_global_error_closed
    (Nat.pos_of_ne_zero (NeZero.ne N)) hΩ hb hg hJ hk₀ hk hσ hm hη hη1 hηm hρ hH
    hCg.le hCg.le hC₀ hK hinside hsep
  refine ⟨R₀,C,max P₀ PE,hR₀,hC,le_max_left _ _,hP₀.trans_le (le_max_left _ _),?_⟩
  intro p hp₀ hp κ ξ₀ d z U V hz hU2 hV2 hUc hVc hU0 hV0 hpos he hrough
  have hdP : PE ≤ d.p := by
    dsimp only [d]
    rw [(A p hp₀).hdp]
    exact (le_max_right _ _).trans hp
  have hdpe : d.p=p := (A p hp₀).hdp (κ,ξ₀)
  have hdke : d.κ=(κ : ℝ) := (A p hp₀).hdk (κ,ξ₀)
  have hdxe : d.ξ=(ξ₀ : Fin N → E) := (A p hp₀).hdx (κ,ξ₀)
  have hres := hEstimate d hdP z U V hz hU2 hV2 hUc hVc hU0 hV0 hpos
    (by simpa only [hdpe,hdke] using he) (by simpa only [hdpe] using hrough)
  simpa only [hdpe,hdke,hdxe] using hres

/-- Original core-to-global error lemma, with shooting, matching and decay
parameters supplied internally from the fixed manuscript setup. -/
theorem original_core_to_global {N : ℕ} [NeZero N] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {ξstar : Fin N → E} (ha : ξstar∈admissibleConfigurations N Ω)
    (L : (Fin N → E)≃L[ℝ](Fin N → E))
    (hHess : HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit : canonicalInteractionGradient hΩ hb hg ξstar=0) :
    ∃m η : ℝ,2 < m ∧ 0 < η ∧ η < 1 ∧
      OriginalCoreGlobalSupply hΩ hb hg k₀ k₁ m η ξstar := by
  obtain ⟨m,l,u,σ,η,hJ,hm0,hm,hσ,hσ2,hη,hη1,hηm⟩ := construction_parameter_selection hk₀ hk
  exact ⟨m,η,hm0,hη,hη1,original_core_to_global_with_parameters hΩ hb hg hJ hk₀ hk hm hσ hσ2
    hη hη1 hηm ha L hHess hcrit⟩

end RadialPower.CoreGlobal
