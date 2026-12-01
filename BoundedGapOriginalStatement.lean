import FineScalesOriginalStatement
import BoundedGapActualHeights
import BoundedGapScaleTransfer

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric RadialShooting
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.BoundedGap
open FineScales IndividualPeaks Matching MatchingGreen Geometric ProjectedLinear LinearInverse
  NonlinearFixedPoint ProjectionCell TransportCorrection ReducedEquations TubeUniqueness
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The literal physical scale and both whole-open-core maximum values,
with uniform errors for a signed exponent difference. -/
def ActualBoundedGapBounds {N:ℕ} {Ω:Set Plane} {hΩ:IsOpen Ω}
    {hb:Bornology.IsBounded Ω} {hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg Cr m η Ccorr:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→Plane)}
    (d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K)
    (a:ActualNonlinearCorrection d χ η Ccorr) (ρ₀ θ C:ℝ) : Prop :=
  ∀i:Fin N,
    let U:=fun x:Plane=>d.sumU x+a.φ x
    let V:=fun x:Plane=>d.sumV x+a.ψ x
    let Φ:=configurationPhi (canonicalRobin hΩ hb hg)
      (fun x y=>canonicalGreen hΩ hb hg (x,y)) d.ξ i
    ∃xU xV:Plane,PhysicalCorePeak U (d.ξ i) ρ₀ xU ∧
      PhysicalCorePeak V (d.ξ i) ρ₀ xV ∧
      IsGreatest (U '' ball (d.ξ i) ρ₀) (U xU) ∧
      IsGreatest (V '' ball (d.ξ i) ρ₀) (V xV) ∧
      sSup (U '' ball (d.ξ i) ρ₀)=U xU ∧
      sSup (V '' ball (d.ξ i) ρ₀)=V xV ∧
      (∃e:ℝ,|e|≤C/d.p ∧
        Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))=
          Real.exp (-d.p/4)*Real.exp (-2*Real.pi*Φ-(3/2)*Real.log 2-3/4-θ/8+e)) ∧
      |U xU/Real.exp (1/2)-(1+(-Real.log d.p+4*Real.pi*Φ+3*Real.log 2+2-θ/4)/d.p)|+
      |V xV/Real.exp (1/2)-(1+(-Real.log d.p+4*Real.pi*Φ+3*Real.log 2+2+θ/4)/d.p)|
        ≤C*(Real.log d.p)^2/d.p^2

/-- One actual selected family works for every fixed bound on the signed
gap. Thresholds and errors are chosen before p, the gap and core index. -/
def OriginalBoundedGapSupply {N:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (m η:ℝ) (ξstar:Fin N→Plane) : Prop :=
  ∃R ρ:ℝ,∃χ:ℝ→ℝ,∃H Cg P₀ Ccorr Cforce:ℝ,
    0<R ∧ 0<ρ ∧ 0≤H ∧ 0<Cg ∧ 0<P₀ ∧ 0<Ccorr ∧ 0<Cforce ∧
    IsCompact (closedBall ξstar R) ∧ Convex ℝ (closedBall ξstar R) ∧
    closedBall ξstar R⊆admissibleConfigurations N Ω ∧
    ContDiff ℝ ∞ χ ∧ (∀s,χ s∈Icc (0:ℝ) 1) ∧
    (∀s,0 ≤ s → s ≤ ρ → χ s=1) ∧ (∀s,2*ρ ≤ s → χ s=0) ∧
    (∀ξ∈closedBall ξstar R,∀i,ball (ξ i) (4*ρ)⊆Ω) ∧
    (∀ξ∈closedBall ξstar R,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
    ∃A:(p:ℝ) → P₀ ≤ p → ActualC1ReducedFamily hΩ hb hg (1/2) (3/2) ρ H Cg
      m η Ccorr Cforce p χ (closedBall ξstar R),
    ∃Ξ:(p:ℝ) → P₀ ≤ p → Icc (1/2:ℝ) (3/2) → closedBall ξstar R,
      (∀p hp,Continuous (Ξ p hp)) ∧
      (∀p hp κ,((Ξ p hp κ):Fin N→Plane)∈ball ξstar R ∧
        (A p hp).ambientForce κ (Ξ p hp κ)=0 ∧
        (∃!ξ:ball ξstar R,(A p hp).ambientForce κ ξ=0)) ∧
      ∃ρ₀:ℝ,0<ρ₀ ∧ ρ₀≤ρ/2 ∧
      ∀Θ:ℝ,0 ≤ Θ → ∃P C:ℝ,P₀ ≤ P ∧ 0 < P ∧ 0 < C ∧
        ∀p (hp₀:P₀ ≤ p),P ≤ p → ∀θ:ℝ,|θ| ≤ Θ →
          ∃κ:Icc (1/2:ℝ) (3/2),(κ:ℝ)=1+θ/p ∧
          let t:=(κ,Ξ p hp₀ κ)
          let d:=(A p hp₀).d t
          let a:=(A p hp₀).a t
          PositiveClassicalPair Ω p (p+θ) ((d.closedU,d.closedV)+a.closedPair) ∧
            ActualBoundedGapBounds d a ρ₀ θ C

theorem bounded_gap_of_original_fine_scales {N:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {m η:ℝ} {ξstar:Fin N→Plane}
    (hFine:OriginalFineScalesSupply hΩ hb hg (1/2) (3/2) m η ξstar) :
    OriginalBoundedGapSupply hΩ hb hg m η ξstar := by
  classical
  obtain ⟨_hrad,R,ρ,χ,H,Cg,P₀,Ccorr,Cforce,hR,hρ,hH,hCg,hP₀,hCc,hCf,hK,hConv,hsub,
    hχ,hχb,hone,hcut,hinside,hsep,A,Ξ,hΞ,hzero,ρ₀,PF,CF,hρ₀,hρ₀ρ,hPFbase,hPF,hCF,hfamily⟩:=hFine
  obtain ⟨Cr,hCr,hRadial⟩:=signed_gap_actual_radial_constants
  refine ⟨R,ρ,χ,H,Cg,P₀,Ccorr,Cforce,hR,hρ,hH,hCg,hP₀,hCc,hCf,hK,hConv,hsub,
    hχ,hχb,hone,hcut,hinside,hsep,A,Ξ,hΞ,hzero,ρ₀,hρ₀,hρ₀ρ,?_⟩
  intro Θ hΘ
  obtain ⟨PH,CH,hPH,hCH,hHeight⟩:=actual_fine_scale_height_bounded_gap hΩ hb hg hK hsub hΘ hCF.le
  let P:=PF+PH+2*Θ+1
  let C:=CH+CF+Cr*Θ+Θ^2/8+1
  have hP:0<P:=by dsimp [P]; positivity
  have hC:0<C:=by dsimp [C]; positivity
  have hCP:CF+Cr*Θ+Θ^2/8≤C:=by dsimp [C]; linarith
  have hCHC:CH≤C:=by
    dsimp [C]
    linarith [mul_nonneg hCr.le hΘ, sq_nonneg Θ]
  refine ⟨P,C,by dsimp [P]; linarith,hP,hC,?_⟩
  intro p hp₀ hp θ hθ
  have hpF:PF≤p:=by dsimp [P] at hp; linarith
  have hpH:PH≤p:=by dsimp [P] at hp; linarith
  have hpΘ:2*Θ≤p:=by dsimp [P] at hp; linarith
  have hpp:0<p:=hP.trans_le hp
  have hrates:=signed_gap_leading_rates hpp hΘ hθ hpΘ
  let κ:Icc (1/2:ℝ) (3/2):=⟨1+θ/p,hrates.1,hrates.2.1⟩
  refine ⟨κ,rfl,?_⟩
  let t:=(κ,Ξ p hp₀ κ)
  let d:=(A p hp₀).d t
  let a:=(A p hp₀).a t
  have hdp:d.p=p:=(A p hp₀).hdp t
  have hdk:d.κ=1+θ/d.p:=by rw [hdp]; exact (A p hp₀).hdk t
  have hdpos:0<d.p:=by rw [hdp]; exact hpp
  have hdlarge:2*Θ≤d.p:=by rw [hdp]; exact hpΘ
  have hdH:PH≤d.p:=by rw [hdp]; exact hpH
  obtain ⟨hpositive,hbounds⟩:=hfamily p hp₀ hpF κ
  have hq:(κ:ℝ)*p=p+θ:=by dsimp [κ]; field_simp
  refine ⟨by simpa only [hq] using hpositive,?_⟩
  intro i U V Φ
  obtain ⟨xU,xV,hpeakU,hpeakV,hmaxU,hmaxV,hsupU,hsupV,hdata⟩:=hbounds i
  refine ⟨xU,xV,hpeakU,hpeakV,hmaxU,hmaxV,hsupU,hsupV,?_,?_⟩
  · have hradial:=hRadial d.p θ Θ hdpos hΘ hθ hdlarge
    have hlambda:|radialLambda (1+θ/d.p)-((3/2:ℝ)*Real.log 2+3/4)|≤Cr*Θ/d.p:=by
      linarith [abs_nonneg (massRatioParameter globalSolution (1+θ/d.p))]
    have hell:|(d.z i).1-(2*Real.pi*Φ+radialLambda (1+θ/d.p))|≤CF/d.p:=by
      simpa only [←hdk] using hdata.2.2.2.1
    obtain ⟨e,he,hscale⟩:=signed_gap_scale_transfer hdpos hΘ hθ hdlarge hell hlambda
    refine ⟨e,he.trans (div_le_div_of_nonneg_right hCP hdpos.le),?_⟩
    rw [←hdk] at hscale
    convert hscale using 1
    congr 2
    ring
  · have hh:=hHeight d a ρ₀ θ hdH hθ hdk i xU xV hdata
    exact hh.trans (by
      apply div_le_div_of_nonneg_right _ (sq_nonneg d.p)
      exact mul_le_mul_of_nonneg_right hCHC (sq_nonneg (Real.log d.p)))

/-- The complete bounded signed-gap corollary for the original positive
solutions, with all analytic constants and parameters internally derived. -/
theorem original_bounded_gap {N:ℕ} [NeZero N] {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x) (hconn:IsPreconnected Ω)
    {ξstar:Fin N→Plane} (ha:ξstar∈admissibleConfigurations N Ω)
    (L:(Fin N→Plane)≃L[ℝ](Fin N→Plane))
    (hHess:HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit:canonicalInteractionGradient hΩ hb hg ξstar=0) :
    ∃m η:ℝ,2 < m ∧ 0 < η ∧ η < 1 ∧ OriginalBoundedGapSupply hΩ hb hg m η ξstar := by
  obtain ⟨m,η,hm,hη,hη1,hfine⟩:=original_fine_scales hΩ hb hg hconn
    (show (0:ℝ)<1/2 by norm_num) (show (1/2:ℝ)≤3/2 by norm_num) ha L hHess hcrit
  exact ⟨m,η,hm,hη,hη1,bounded_gap_of_original_fine_scales hΩ hb hg hfine⟩

end RadialPower.BoundedGap
