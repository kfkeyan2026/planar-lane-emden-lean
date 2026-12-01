import ReverseBoundedGapActualSequence
import ReverseBoundedGapConstructedBounds
import ReverseBoundedGapCoreMax

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric RadialShooting
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.ReverseBoundedGap
open BoundedGap LocalDefects FineScales IndividualPeaks Matching MatchingGreen Geometric ProjectedLinear LinearInverse
  NonlinearFixedPoint ProjectionCell TransportCorrection ReducedEquations TubeUniqueness
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- One actual selected family works for every fixed bound on the signed
gap. Thresholds and errors are chosen before p, the gap and core index. -/
def OriginalReverseBoundedGapSupply {N:ℕ} {Ω:Set Plane}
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
      ∀Θ:ℝ,0 ≤ Θ → ∃P C B:ℝ,P₀ ≤ P ∧ 0 < P ∧ 0 < C ∧ 0 < B ∧
        ∀p (hp₀:P₀ ≤ p),P ≤ p → ∀θ:ℝ,|θ| ≤ Θ →
          ∃κ:Icc (1/2:ℝ) (3/2),(κ:ℝ)=1+θ/p ∧
          let t:=(κ,Ξ p hp₀ κ)
          let d:=(A p hp₀).d t
          let a:=(A p hp₀).a t
          PositiveClassicalPair Ω p (p+θ) ((d.closedU,d.closedV)+a.closedPair) ∧
            ActualBoundedGapBounds d a ρ₀ θ C ∧
            (∀i:Fin N,d.p*|amplitudeU d.p (d.κ*d.p)
              (d.p*concentrationRate d.κ+(d.z i).1)-
              amplitudeV d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1)|≤B) ∧
            (∀i:Fin N,d.p*|sSup ((fun x:Plane=>d.sumU x+a.φ x) '' ball (d.ξ i) ρ₀)-
              sSup ((fun x:Plane=>d.sumV x+a.ψ x) '' ball (d.ξ i) ρ₀)|≤B)

/-- Strengthen the already constructed bounded-gap family without replacing
its solution, selected centers, matching data or whole-core maxima. -/
theorem reverse_bounded_gap_of_original_bounded_gap {N:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {m η:ℝ} {ξstar:Fin N→Plane}
    (hOrig:OriginalBoundedGapSupply hΩ hb hg m η ξstar) :
    OriginalReverseBoundedGapSupply hΩ hb hg m η ξstar := by
  classical
  obtain ⟨R,ρ,χ,H,Cg,P₀,Ccorr,Cforce,hR,hρ,hH,hCg,hP₀,hCc,hCf,hK,hConv,hsub,
    hχ,hχb,hone,hcut,hinside,hsep,A,Ξ,hΞ,hzero,ρ₀,hρ₀,hρ₀ρ,hfamily⟩ := hOrig
  refine ⟨R,ρ,χ,H,Cg,P₀,Ccorr,Cforce,hR,hρ,hH,hCg,hP₀,hCc,hCf,hK,hConv,hsub,
    hχ,hχb,hone,hcut,hinside,hsep,A,Ξ,hΞ,hzero,ρ₀,hρ₀,hρ₀ρ,?_⟩
  intro Θ hΘ
  obtain ⟨P,C,hbase,hP,hC,hdata⟩ := hfamily Θ hΘ
  obtain ⟨PA,CA,hPA,hCA,hamp⟩ := actual_matching_amplitude_gap hH hΘ
  obtain ⟨PM,CM,hPM,hCM,hmax⟩ := core_heights_gap_from_expansions hΘ hC.le
  let Q := P+PA+PM
  let B := CA+CM
  refine ⟨Q,C,B,by dsimp [Q]; linarith,by dsimp [Q]; positivity,
    hC,by dsimp [B]; positivity,?_⟩
  intro p hp₀ hpQ θ hθ
  have hp : P≤p := by dsimp [Q] at hpQ; linarith
  have hpA : PA≤p := by dsimp [Q] at hpQ; linarith
  have hpM : PM≤p := by dsimp [Q] at hpQ; linarith
  have hpp : 0<p := hP.trans_le hp
  obtain ⟨κ,hκ,hpos,hbounds⟩ := hdata p hp₀ hp θ hθ
  let t := (κ,Ξ p hp₀ κ)
  let d := (A p hp₀).d t
  let a := (A p hp₀).a t
  have hdp : d.p=p := (A p hp₀).hdp t
  have hdk : d.κ=(κ:ℝ) := (A p hp₀).hdk t
  have hgap : |d.κ*d.p-d.p|≤Θ := by
    rw [hdp,hdk,hκ]
    have he : (1+θ/p)*p-p=θ := by field_simp; ring
    simpa only [he] using hθ
  refine ⟨κ,hκ,hpos,hbounds,?_,?_⟩
  · intro i
    have hh := hamp d.p d.κ (d.z i).1 (by simpa only [hdp] using hpA)
      d.hκ (d.hz i).1 hgap
    exact hh.trans (by dsimp [B]; linarith)
  · intro i
    obtain ⟨xU,xV,_hpU,_hpV,_hmU,_hmV,hsU,hsV,_hscale,hheight⟩ := hbounds i
    change d.p*|sSup ((fun x:Plane=>d.sumU x+a.φ x) '' ball (d.ξ i) ρ₀)-
      sSup ((fun x:Plane=>d.sumV x+a.ψ x) '' ball (d.ξ i) ρ₀)|≤B
    rw [hsU,hsV]
    have hh := hmax d.p θ
      (-Real.log d.p+4*Real.pi*configurationPhi (canonicalRobin hΩ hb hg)
        (fun x y=>canonicalGreen hΩ hb hg (x,y)) d.ξ i+3*Real.log 2+2)
      (d.sumU xU+a.φ xU) (d.sumV xV+a.ψ xV)
      (by simpa only [hdp] using hpM) hθ hheight
    exact hh.trans (by dsimp [B]; linarith)

/-- Original bounded-gap necessary implication, on the same positive local
sequence and with the original PDE hypotheses internally supplying limits. -/
theorem original_bounded_gap_necessity {D:PlanarPDE.Domain}
    (s:PositiveLocalSequence D) {U V:Plane→ℝ}
    (hU:ContDiff ℝ 2 U) (hV:ContDiff ℝ 2 V)
    (hu:∀K:ℝ,TendstoUniformlyOn s.U U atTop (closedBall (0:Plane) K))
    (hv:∀K:ℝ,TendstoUniformlyOn s.V V atTop (closedBall (0:Plane) K))
    (hu2:∀x,Tendsto (fun n=>iteratedFDeriv ℝ 2 (s.U n) x) atTop
      (𝓝 (iteratedFDeriv ℝ 2 U x)))
    (hv2:∀x,Tendsto (fun n=>iteratedFDeriv ℝ 2 (s.V n) x) atTop
      (𝓝 (iteratedFDeriv ℝ 2 V x)))
    (ht:s.ExtendedOrdinaryTightness)
    (hbu:Tendsto s.boundaryU atTop (𝓝 0))
    (hbv:Tendsto s.boundaryV atTop (𝓝 0))
    (hr:Tendsto (fun n=>s.q n/s.p n) atTop (𝓝 1))
    (hclose:∃C:ℝ,0<C ∧ ∀n,s.p n*|s.A n-s.B n|≤C) :
    ∃C:ℝ,0<C ∧ ∀n,|s.q n-s.p n|≤C :=
  (actual_bounded_gap_iff_amplitude_gap s hU hV hu hv hu2 hv2 ht hbu hbv hr).mp hclose

/-- Original converse for the same constructed family. All fixed signed-gap
bounds are handled by thresholds before p, the gap, and the core index. -/
theorem original_constructed_bounded_gap_converse {N:ℕ} [NeZero N] {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x) (hconn:IsPreconnected Ω)
    {ξstar:Fin N→Plane} (ha:ξstar∈admissibleConfigurations N Ω)
    (L:(Fin N→Plane)≃L[ℝ](Fin N→Plane))
    (hHess:HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit:canonicalInteractionGradient hΩ hb hg ξstar=0) :
    ∃m η:ℝ,2 < m ∧ 0 < η ∧ η < 1 ∧ OriginalReverseBoundedGapSupply hΩ hb hg m η ξstar := by
  obtain ⟨m,η,hm,hη,hη1,hs⟩ := original_bounded_gap hΩ hb hg hconn ha L hHess hcrit
  exact ⟨m,η,hm,hη,hη1,reverse_bounded_gap_of_original_bounded_gap hΩ hb hg hs⟩

end RadialPower.ReverseBoundedGap

