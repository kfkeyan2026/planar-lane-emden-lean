import IndividualPeaksOriginalStatement
import FineScalesChosenData
import FineScalesCoreMaximumValue

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric RadialShooting
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.FineScales
open IndividualPeaks Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionCell TransportCorrection ReducedEquations TubeModulation TubeUniqueness CoreAccuracy
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The constants are the actual radial-integral constants, and solve the
original nonsingular two by two matching system. -/
def FineRadialConstants (k₀ k₁:ℝ) : Prop :=
  ∀κ∈Icc k₀ k₁,0 < radialDet κ ∧
    radialA κ*radialLambda κ+(radialAP κ/radialB κ)*radialT κ=radialJu κ ∧
    radialB κ*radialLambda κ+(radialBP κ/radialB κ)*radialT κ=radialJv κ

/-- Whole-open-core maximum values are attained at the same genuine
physical peaks. The transparent final field contains all three fine rates. -/
def ActualFineScalesBounds {N:ℕ} {Ω:Set Plane}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg Cr m η Ccorr:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→Plane)}
    (d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K)
    (a:ActualNonlinearCorrection d χ η Ccorr) (ρ₀ C:ℝ) : Prop :=
  ∀i:Fin N,
    let U:=fun x:Plane=>d.sumU x+a.φ x
    let V:=fun x:Plane=>d.sumV x+a.ψ x
    ∃xU xV:Plane,PhysicalCorePeak U (d.ξ i) ρ₀ xU ∧
      PhysicalCorePeak V (d.ξ i) ρ₀ xV ∧
      IsGreatest (U '' ball (d.ξ i) ρ₀) (U xU) ∧
      IsGreatest (V '' ball (d.ξ i) ρ₀) (V xV) ∧
      sSup (U '' ball (d.ξ i) ρ₀)=U xU ∧
      sSup (V '' ball (d.ξ i) ρ₀)=V xV ∧
      ActualFineScaleHeightAt d a ρ₀ C i xU xV

def OriginalFineScalesSupply {N : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (k₀ k₁ m η : ℝ) (ξstar : Fin N → Plane) : Prop :=
  FineRadialConstants k₀ k₁ ∧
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
      ∃ρ₀ P C:ℝ,0 < ρ₀ ∧ ρ₀ ≤ ρ/2 ∧ P₀ ≤ P ∧ 0 < P ∧ 0 < C ∧
      ∀p (hp₀:P₀≤p),P≤p → ∀κ:Icc k₀ k₁,
        let t:=(κ,Ξ p hp₀ κ)
        let d:=(A p hp₀).d t
        let a:=(A p hp₀).a t
        PositiveClassicalPair Ω p ((κ:ℝ)*p) ((d.closedU,d.closedV)+a.closedPair) ∧
          ActualFineScalesBounds d a ρ₀ C

private theorem physicalCorePeak_mono_radius {U:Plane→ℝ} {ξ x:Plane} {r R:ℝ}
    (h:PhysicalCorePeak U ξ R x) (hr:r ≤ R) (hx:x∈ball ξ r) :
    PhysicalCorePeak U ξ r x := by
  refine ⟨hx,h.critical,h.local_max,h.strict_local,h.nondegenerate,h.center_le,?_⟩
  intro z hz hc
  exact h.unique z ((closedBall_subset_closedBall hr) hz) hc

theorem original_fine_scales_with_parameters {N:ℕ} [NeZero N] {Ω:Set Plane}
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
    OriginalFineScalesSupply hΩ hb hg k₀ k₁ m η ξstar := by
  classical
  refine ⟨?_,?_⟩
  · intro κ hκ
    exact ⟨(radial_coefficients_signs (hk₀.trans_le hκ.1)).2.2.2.2,
      actual_leading_constants_solve (hk₀.trans_le hκ.1)⟩
  obtain ⟨R,ρ,χ,H,Cg,P₀,Ccorr,Cforce,D,hR,hρ,hH,hCg,hP₀,hCc,hCf,hD,hK,hConv,hsub,
    hχinf,hχb,hχone,hχcut,hχ01,hnear,hinside,hsep,A,_hopen,_hballconv,_hstar,hA⟩ :=
    actual_original_unique_reduced_zero_with_parameters hΩ hb hg hJ hk₀ hk hm hσ hσ2
      hη hη1 hηm ha L hHess hcrit
  choose Ξ Us Vs hΞ _hΞv _hUV _hUVc hChosen _hContinuity using hA
  have hχ2:ContDiff ℝ 2 χ:=hχinf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hcut:∀s,3*ρ ≤ s → χ s=0:=fun s hs=>hχcut s (by linarith)
  obtain ⟨ρp,PP,Cp,Ch,hρp,hρpρ,hPP,_hCp,_hCh,hPeaks⟩:=actual_physical_individual_peaks
    hΩ hb hg hJ hk₀ hk hm hρ hH hCg.le hCg.le hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ2 hnear hχone hcut hCc
  obtain ⟨ρf,PF,C,hρf,hρfρ,hPF,hC,hFine⟩:=actual_chosen_fine_scale_height_data
    hΩ hb hg hJ hk₀ hk hm hρ hH hCg.le hK hsub hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ2 hnear hχone hcut hCc
  obtain ⟨PC,hPC,hMembership⟩:=chosen_family_constructed_tube_membership hconn hk₀ hk
    hρ hH hCg.le (by linarith : 2 < m) hη hCc hD.le hinside
    (hχinf.of_le (by simp)) hnear ξstar (ball ξstar R) (Metric.ball_mem_nhds _ hR)
  let ρ₀:=min ρp ρf
  have hρ₀:0 < ρ₀:=lt_min hρp hρf
  have hρ₀p:ρ₀ ≤ ρp:=min_le_left _ _
  have hρ₀f:ρ₀ ≤ ρf:=min_le_right _ _
  let lam0:=k₀/(2*(1+k₁))
  have hlam:0 < lam0:=(concentrationRate_compact_bounds hk₀
    (show k₀∈Icc k₀ k₁ from ⟨le_rfl,hk⟩)).1
  obtain ⟨PS,hPS,hSmall⟩:=uniform_physical_scale_small (E:=H) hlam hρ₀
  let P:=P₀+PC+PP+PF+PS
  have hP:0 < P:=by dsimp [P]; positivity
  have hPbase:P₀ ≤ P:=by dsimp [P]; linarith
  refine ⟨R,ρ,χ,H,Cg,P₀,Ccorr,Cforce,hR,hρ,hH,hCg,hP₀,hCc,hCf,
    hK,hConv,hsub,hχinf,hχ01,hχone,hχcut,hinside,hsep,A,Ξ,hΞ,?_,
    ρ₀,P,C,hρ₀,hρ₀p.trans hρpρ,hPbase,hP,hC,?_⟩
  · intro p hp κ
    exact ⟨(hChosen p hp κ).1,(hChosen p hp κ).2.1,(hChosen p hp κ).2.2.1⟩
  · intro p hp₀ hp κ t d a
    have hpC:PC ≤ p:=by dsimp [P] at hp; linarith
    have hpF:PF ≤ p:=by dsimp [P] at hp; linarith
    have hpP:PP ≤ d.p:=by
      change PP ≤ ((A p hp₀).d t).p
      rw [(A p hp₀).hdp t]
      dsimp [P] at hp
      linarith
    have hpS:PS ≤ d.p:=by
      change PS ≤ ((A p hp₀).d t).p
      rw [(A p hp₀).hdp t]
      dsimp [P] at hp
      linarith
    obtain ⟨_hball,_hzero,_hunique,_hinverse,_hraw,hc,hrate,_hrate2⟩:=hChosen p hp₀ κ
    obtain ⟨_hO,hliteral,hU2,hV2,hUC1,hVC1,hU0,hV0,hpos,hPDE,_hsmall⟩:=
      hMembership p hpC (A p hp₀) κ (Ξ p hp₀ κ) hc hrate
    refine ⟨⟨_,_,hliteral,hU2,hV2,hUC1.continuousOn,hVC1.continuousOn,hU0,hV0,hpos,hPDE⟩,?_⟩
    intro i U V
    obtain ⟨xU,xV,hpeakU,hpeakV,hxU,hxV,_hdist,_hhess⟩:=hPeaks d hpP a i
    have hfine:=hFine p Cforce hpF (A p hp₀) t i xU xV hxU hxV hpeakU.critical hpeakV.critical
    obtain ⟨hmaxU,hmaxV,_hδf,hell,hlog,hshape,hheight⟩:=hfine
    let δ:=Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
    have hδρ:δ ≤ ρ₀:=(hSmall d.p (concentrationRate d.κ) (d.z i).1 hpS
      (concentrationRate_compact_bounds hk₀ d.hκ).2.1 (d.hz i).1).2
    have hxU₀:xU∈ball (d.ξ i) ρ₀:=by
      simpa only [mem_ball,dist_eq_norm] using hxU.trans_le hδρ
    have hxV₀:xV∈ball (d.ξ i) ρ₀:=by
      simpa only [mem_ball,dist_eq_norm] using hxV.trans_le hδρ
    have hmaxU₀:IsMaxOn U (closedBall (d.ξ i) ρ₀) xU:=
      fun x hx=>hmaxU ((closedBall_subset_closedBall hρ₀f) hx)
    have hmaxV₀:IsMaxOn V (closedBall (d.ξ i) ρ₀) xV:=
      fun x hx=>hmaxV ((closedBall_subset_closedBall hρ₀f) hx)
    refine ⟨xU,xV,physicalCorePeak_mono_radius hpeakU hρ₀p hxU₀,
      physicalCorePeak_mono_radius hpeakV hρ₀p hxV₀,
      isGreatest_open_core_value hxU₀ hmaxU₀,isGreatest_open_core_value hxV₀ hmaxV₀,
      open_core_sSup_eq_peak hxU₀ hmaxU₀,open_core_sSup_eq_peak hxV₀ hmaxV₀,?_⟩
    exact ⟨hmaxU₀,hmaxV₀,hδρ,hell,hlog,hshape,hheight⟩

/-- Fine scales and actual whole-core peak heights for the original selected
positive solutions, with every auxiliary parameter chosen internally. -/
theorem original_fine_scales {N:ℕ} [NeZero N] {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x) (hconn:IsPreconnected Ω)
    {k₀ k₁:ℝ} (hk₀:0<k₀) (hk:k₀≤k₁)
    {ξstar:Fin N→Plane} (ha:ξstar∈admissibleConfigurations N Ω)
    (L:(Fin N→Plane)≃L[ℝ](Fin N→Plane))
    (hHess:HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit:canonicalInteractionGradient hΩ hb hg ξstar=0) :
    ∃m η:ℝ,2 < m ∧ 0<η ∧ η < 1 ∧ OriginalFineScalesSupply hΩ hb hg k₀ k₁ m η ξstar := by
  obtain ⟨m,l,u,σ,η,hJ,hm0,hm,hσ,hσ2,hη,hη1,hηm⟩:=construction_parameter_selection hk₀ hk
  exact ⟨m,η,hm0,hη,hη1,original_fine_scales_with_parameters hΩ hb hg hconn
    hJ hk₀ hk hm hσ hσ2 hη hη1 hηm ha L hHess hcrit⟩

end RadialPower.FineScales
