import PaperFineScaleData
import FineScalesCoreMaximumValue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.FineScales RadialPower.IndividualPeaks
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open Set Filter Metric RadialShooting
open scoped Topology ContDiff NNReal
namespace PlanarArxiv.Construction
open ReducedEquations NonlinearFixedPoint LinearInverse ProjectionCell Matching Geometric
  MatchingGreen TransportCorrection ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Exact physical peak properties of a single actual corrected pair. -/
def ActualIndividualPeakBounds {N:ℕ} {Ω:Set Plane}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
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

/-- Whole-open-core maximum values are attained at the same genuine
physical peaks. The transparent final field contains all three fine rates. -/
def ActualFineScalesBounds {N:ℕ} {Ω:Set Plane}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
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

private theorem physicalCorePeak_mono_radius {U:Plane→ℝ} {ξ x:Plane} {r R:ℝ}
    (h:PhysicalCorePeak U ξ R x) (hr:r ≤ R) (hx:x∈ball ξ r) :
    PhysicalCorePeak U ξ r x := by
  refine ⟨hx,h.critical,h.local_max,h.strict_local,h.nondegenerate,h.center_le,?_⟩
  intro z hz hc
  exact h.unique z ((closedBall_subset_closedBall hr) hz) hc

theorem actual_refined_core_bounds {N:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀:0 < α₀) (hα₀1:α₀ < 1)
    {k₀ k₁ m l u ρ H Cg Cr σ η Ccorr:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N → Plane)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ → ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone:∀s,0 ≤ s → s ≤ ρ → χ s=1) (hcut:∀s,3*ρ ≤ s → χ s=0)
    (hCcorr:0 < Ccorr) :
    ∃ρ₀ P Cp Ch Cf:ℝ,0 < ρ₀ ∧ ρ₀ ≤ ρ/2 ∧ 0 < P ∧ 0 < Cp ∧ 0 < Ch ∧ 0 < Cf ∧
      ∀d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      ‖d.z-leadingConfiguration d.κ (canonicalRobin hΩ hb hg)
        (fun x y=>canonicalGreen hΩ hb hg (x,y)) d.ξ‖ ≤ 1→
      ∀a:ActualNonlinearCorrection d χ η Ccorr,
        ActualIndividualPeakBounds d a ρ₀ Cp Ch ∧ ActualFineScalesBounds d a ρ₀ Cf := by
  obtain ⟨ρp,PP,Cp,Ch,hρp,hρpρ,hPP,hCp,hCh,hPeaks⟩:=actual_physical_individual_peaks
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hCcorr
  obtain ⟨ρf,PF,Cf,hρf,hρfρ,hPF,hCf,hFine⟩:=actual_fine_scale_height_data
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hsub hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hCcorr
  let ρ₀:=min ρp ρf
  have hρ₀:0 < ρ₀:=lt_min hρp hρf
  have hρ₀p:ρ₀ ≤ ρp:=min_le_left _ _
  have hρ₀f:ρ₀ ≤ ρf:=min_le_right _ _
  let lam0:=k₀/(2*(1+k₁))
  have hlam:0 < lam0:=(concentrationRate_compact_bounds hk₀
    (show k₀∈Icc k₀ k₁ from ⟨le_rfl,hk⟩)).1
  obtain ⟨PS,hPS,hSmall⟩:=uniform_physical_scale_small (E:=H) hlam hρ₀
  refine ⟨ρ₀,PP+PF+PS,Cp,Ch,Cf,hρ₀,hρ₀p.trans hρpρ,by positivity,hCp,hCh,hCf,?_⟩
  intro d hp htube a
  have hpP:PP≤d.p:=by linarith
  have hpF:PF≤d.p:=by linarith
  have hpS:PS≤d.p:=by linarith
  have hpeaks:ActualIndividualPeakBounds d a ρ₀ Cp Ch:=by
    intro i L δ A B ε s U V
    obtain ⟨xU,xV,hpeakU,hpeakV,hxU,hxV,hdist,hhess⟩:=hPeaks d hpP a i
    have hδρ:δ ≤ ρ₀:=(hSmall d.p (concentrationRate d.κ) (d.z i).1 hpS
      (concentrationRate_compact_bounds hk₀ d.hκ).2.1 (d.hz i).1).2
    have hxU₀:xU∈ball (d.ξ i) ρ₀:=by
      simpa only [mem_ball,dist_eq_norm] using hxU.trans_le hδρ
    have hxV₀:xV∈ball (d.ξ i) ρ₀:=by
      simpa only [mem_ball,dist_eq_norm] using hxV.trans_le hδρ
    exact ⟨xU,xV,physicalCorePeak_mono_radius hpeakU hρ₀p hxU₀,
      physicalCorePeak_mono_radius hpeakV hρ₀p hxV₀,hxU,hxV,hdist,hhess⟩
  refine ⟨hpeaks,?_⟩
  intro i U V
  obtain ⟨xU,xV,hpeakU,hpeakV,hxU,hxV,_hdist,_hhess⟩:=hpeaks i
  obtain ⟨hmaxU,hmaxV,_hδf,hell,hlog,hshape,hheight⟩:=
    hFine d hpF htube a i xU xV hxU hxV hpeakU.critical hpeakV.critical
  let δ:=Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
  have hδρ:δ ≤ ρ₀:=(hSmall d.p (concentrationRate d.κ) (d.z i).1 hpS
    (concentrationRate_compact_bounds hk₀ d.hκ).2.1 (d.hz i).1).2
  have hmaxU₀:IsMaxOn U (closedBall (d.ξ i) ρ₀) xU:=
    fun x hx=>hmaxU ((closedBall_subset_closedBall hρ₀f) hx)
  have hmaxV₀:IsMaxOn V (closedBall (d.ξ i) ρ₀) xV:=
    fun x hx=>hmaxV ((closedBall_subset_closedBall hρ₀f) hx)
  exact ⟨xU,xV,hpeakU,hpeakV,
    isGreatest_open_core_value hpeakU.mem_ball hmaxU₀,
    isGreatest_open_core_value hpeakV.mem_ball hmaxV₀,
    open_core_sSup_eq_peak hpeakU.mem_ball hmaxU₀,
    open_core_sSup_eq_peak hpeakV.mem_ball hmaxV₀,
    hmaxU₀,hmaxV₀,hδρ,hell,hlog,hshape,hheight⟩

end PlanarArxiv.Construction
