import CoreAccuracyOriginalStatement
import IndividualPeaksActualPhysicalPeaks

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric RadialShooting
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.IndividualPeaks
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionCell TransportCorrection ReducedEquations TubeModulation TubeUniqueness CoreAccuracy
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Exact physical peak properties of a single actual corrected pair. -/
def ActualIndividualPeakBounds {N:ℕ} {Ω:Set Plane}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg Cr m η Ccorr:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→Plane)}
    (d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K)
    (a:ActualNonlinearCorrection d χ η Ccorr) (ρs C Ch:ℝ) : Prop :=
    ∀i:Fin N,
      let L:=d.p*concentrationRate d.κ+(d.z i).1
        let δ:=Real.exp (-L)
        let A:=amplitudeU d.p (d.κ*d.p) L
        let B:=amplitudeV d.p (d.κ*d.p) L
        let ε:=Real.exp (-(d.p*concentrationRate d.κ))
        let s:=massRatioParameter globalSolution d.κ
        let U:=fun x:Plane=> d.sumU x+a.φ x
        let V:=fun x:Plane=> d.sumV x+a.ψ x
        ∃xU xV:Plane,PhysicalCorePeak U (d.ξ i) ρs xU ∧
          PhysicalCorePeak V (d.ξ i) ρs xV ∧
          ‖xU-d.ξ i‖ < δ ∧ ‖xV-d.ξ i‖ < δ ∧
          ‖xU-d.ξ i‖+‖xV-d.ξ i‖ ≤ C*d.p*δ*ε^η ∧
          ‖((d.κ*d.p)*δ^2/A) • fderiv ℝ (fderiv ℝ U) xU-
              (-(1:ℝ)/2) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ)‖+
          ‖(d.p*δ^2/B) • fderiv ℝ (fderiv ℝ V) xV-
              (-Real.exp s/2) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ)‖ ≤ Ch/d.p

def OriginalIndividualPeaksSupply {N : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (k₀ k₁ m η : ℝ) (ξstar : Fin N → Plane) : Prop :=
  ∃ R ρ : ℝ, ∃ χ : ℝ → ℝ, ∃ H Cg P₀ Ccorr Cforce : ℝ,
    0 < R ∧ 0 < ρ ∧ 0 ≤ H ∧ 0 < Cg ∧ 0 < P₀ ∧ 0 < Ccorr ∧ 0 < Cforce ∧
    IsCompact (closedBall ξstar R) ∧ Convex ℝ (closedBall ξstar R) ∧
    closedBall ξstar R ⊆ admissibleConfigurations N Ω ∧
    ContDiff ℝ ∞ χ ∧ (∀ s, χ s ∈ Icc (0 : ℝ) 1) ∧
    (∀ s, 0 ≤ s → s ≤ ρ → χ s = 1) ∧ (∀ s, 2 * ρ ≤ s → χ s = 0) ∧
    (∀ ξ ∈ closedBall ξstar R, ∀ i, ball (ξ i) (4 * ρ) ⊆ Ω) ∧
    (∀ ξ ∈ closedBall ξstar R, ∀ i j, i ≠ j →
      Disjoint (ball (ξ i) (4 * ρ)) (ball (ξ j) (4 * ρ))) ∧
    ∃ A : (p : ℝ) → P₀ ≤ p → ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg
      m η Ccorr Cforce p χ (closedBall ξstar R),
    ∃ Ξ : (p : ℝ) → P₀ ≤ p → Icc k₀ k₁ → closedBall ξstar R,
      (∀ p hp, Continuous (Ξ p hp)) ∧
      (∀ p hp κ, ((Ξ p hp κ) : Fin N → Plane) ∈ ball ξstar R ∧
        (A p hp).ambientForce κ (Ξ p hp κ) = 0 ∧
        (∃! ξ : ball ξstar R, (A p hp).ambientForce κ ξ = 0)) ∧

      ∃ρs P C Ch:ℝ,0<ρs ∧ ρs≤ρ/2 ∧ P₀≤P ∧ 0<P ∧ 0<C ∧ 0<Ch ∧
      ∀p (hp₀:P₀≤p),P≤p→∀κ:Icc k₀ k₁,
        let t:=(κ,Ξ p hp₀ κ)
        let d:=(A p hp₀).d t
        let a:=(A p hp₀).a t
        PositiveClassicalPair Ω p ((κ:ℝ)*p) ((d.closedU,d.closedV)+a.closedPair) ∧
          ActualIndividualPeakBounds d a ρs C Ch

/-- All original peak conclusions for the same selected positive actual
family; the thresholds are chosen before p, kappa and the core index. -/
theorem original_individual_peaks_with_parameters {N:ℕ} [NeZero N] {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x) (hconn:IsPreconnected Ω)
    {k₀ k₁ m l u σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2 + σ < m) (hσ:0<σ) (hσ2:σ≤2)
    (hη:0<η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {ξstar:Fin N→Plane} (ha:ξstar∈admissibleConfigurations N Ω)
    (L:(Fin N→Plane)≃L[ℝ](Fin N→Plane))
    (hHess:HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit:canonicalInteractionGradient hΩ hb hg ξstar=0) :
    OriginalIndividualPeaksSupply hΩ hb hg k₀ k₁ m η ξstar := by
  classical
  obtain ⟨R,ρ,χ,H,Cg,P₀,Ccorr,Cforce,D,hR,hρ,hH,hCg,hP₀,hCc,hCf,hD,hK,hConv,hsub,
    hχinf,hχb,hχone,hχcut,hχ01,hnear,hinside,hsep,A,_hopen,_hballconv,_hstar,hA⟩ :=
    actual_original_unique_reduced_zero_with_parameters hΩ hb hg hJ hk₀ hk hm hσ hσ2
      hη hη1 hηm ha L hHess hcrit
  choose Ξ Us Vs hΞ _hΞv _hUV _hUVc hChosen _hContinuity using hA
  obtain ⟨ρs,PP,C,Ch,hρs,hρsρ,hPP,hC,hCh,hPeaks⟩:=actual_physical_individual_peaks
    hΩ hb hg hJ hk₀ hk hm hρ hH hCg.le hCg.le hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb (hχinf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) hnear hχone
    (fun s hs=>hχcut s (by linarith)) hCc
  obtain ⟨PC,_hPC,hMembership⟩:=chosen_family_constructed_tube_membership hconn hk₀ hk
    hρ hH hCg.le (by linarith : 2 < m) hη hCc hD.le hinside
    (hχinf.of_le (by simp)) hnear ξstar (ball ξstar R) (Metric.ball_mem_nhds _ hR)
  refine ⟨R,ρ,χ,H,Cg,P₀,Ccorr,Cforce,hR,hρ,hH,hCg,hP₀,hCc,hCf,
    hK,hConv,hsub,hχinf,hχ01,hχone,hχcut,hinside,hsep,A,Ξ,hΞ,?_,
    ρs,max P₀ (max PC PP),C,Ch,hρs,hρsρ,le_max_left _ _,
    hP₀.trans_le (le_max_left _ _),hC,hCh,?_⟩
  · intro p hp κ
    exact ⟨(hChosen p hp κ).1,(hChosen p hp κ).2.1,(hChosen p hp κ).2.2.1⟩
  · intro p hp₀ hp κ t d a
    have hpC:PC≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans hp)
    have hpP:PP≤d.p:=by
      change PP≤((A p hp₀).d t).p
      rw [(A p hp₀).hdp t]
      exact (le_max_right PC PP).trans ((le_max_right P₀ (max PC PP)).trans hp)
    obtain ⟨_hball,_hzero,_hunique,_hinverse,_hraw,hc,hrate,_hrate2⟩:=hChosen p hp₀ κ
    obtain ⟨_hO,hliteral,hU2,hV2,hUC1,hVC1,hU0,hV0,hpos,hPDE,_hsmall⟩:=
      hMembership p hpC (A p hp₀) κ (Ξ p hp₀ κ) hc hrate
    exact ⟨⟨_,_,hliteral,hU2,hV2,hUC1.continuousOn,hVC1.continuousOn,hU0,hV0,hpos,hPDE⟩,
      hPeaks d hpP a⟩

/-- Original individual critical peaks with all auxiliary parameters
selected internally and quantitative uniform O(1/p) Hessian errors. -/
theorem original_individual_peaks {N:ℕ} [NeZero N] {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x) (hconn:IsPreconnected Ω)
    {k₀ k₁:ℝ} (hk₀:0<k₀) (hk:k₀≤k₁)
    {ξstar:Fin N→Plane} (ha:ξstar∈admissibleConfigurations N Ω)
    (L:(Fin N→Plane)≃L[ℝ](Fin N→Plane))
    (hHess:HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit:canonicalInteractionGradient hΩ hb hg ξstar=0) :
    ∃m η:ℝ,2 < m ∧ 0<η ∧ η < 1 ∧ OriginalIndividualPeaksSupply hΩ hb hg k₀ k₁ m η ξstar := by
  obtain ⟨m,l,u,σ,η,hJ,hm0,hm,hσ,hσ2,hη,hη1,hηm⟩:=construction_parameter_selection hk₀ hk
  exact ⟨m,η,hm0,hη,hη1,original_individual_peaks_with_parameters hΩ hb hg hconn
    hJ hk₀ hk hm hσ hσ2 hη hη1 hηm ha L hHess hcrit⟩

end RadialPower.IndividualPeaks
