import PaperFineScalesMatchingRemainders
import PaperFineScalesActualHeights
import PaperFineScalesActualCoreMax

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

/-- Fine asymptotics at the same actual peak points, including whole-core
maximality. All three error orders use one uniform constant. -/
def ActualFineScaleHeightAt {N:ℕ} {Ω:Set Plane} {hΩ:IsOpen Ω}
    {hb:Bornology.IsBounded Ω} {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg Cr m η Ccorr:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→Plane)}
    (d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K)
    (a:ActualNonlinearCorrection d χ η Ccorr) (ρs C:ℝ) (i:Fin N) (xU xV:Plane) : Prop :=
  let δ:=Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
  let ellstar:=2*Real.pi*configurationPhi (canonicalRobin hΩ hb hg)
    (fun x y=>canonicalGreen hΩ hb hg (x,y)) d.ξ i+radialLambda d.κ
  let s₀:=massRatioParameter globalSolution d.κ
  let U:=fun x:Plane=>d.sumU x+a.φ x
  let V:=fun x:Plane=>d.sumV x+a.ψ x
  IsMaxOn U (closedBall (d.ξ i) ρs) xU ∧
  IsMaxOn V (closedBall (d.ξ i) ρs) xV ∧ δ ≤ ρs ∧
  |(d.z i).1-ellstar| ≤ C/d.p ∧
  |Real.log (1/δ)-(d.p*(d.κ*d.p)/(2*(d.p+d.κ*d.p))+ellstar)| ≤ C/d.p ∧
  |(matchedProfile d.p d.κ (d.z i).2 d.hp d.hq).u 0-(s₀+radialT d.κ/d.p)| ≤ C/d.p^2 ∧
  |U xU/Real.exp (1/(1+d.κ))-
    (1+(-Real.log d.p+2*concentrationRate d.κ+2*ellstar+s₀)/(d.κ*d.p))|+
  |V xV/Real.exp (d.κ/(1+d.κ))-
    (1+(-Real.log d.p-Real.log d.κ+2*concentrationRate d.κ/d.κ+2*ellstar)/d.p)|
    ≤ C*(Real.log d.p)^2/d.p^2


/-- Fine scale and height estimates for every actual correction on the same matching branch. -/
theorem actual_fine_scale_height_data {N:ℕ} {Ω:Set Plane}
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
    ∃ρs P C:ℝ,0 < ρs ∧ ρs ≤ ρ/2 ∧ 0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      ‖d.z-leadingConfiguration d.κ (canonicalRobin hΩ hb hg)
        (fun x y=>canonicalGreen hΩ hb hg (x,y)) d.ξ‖ ≤ 1→
      ∀a:ActualNonlinearCorrection d χ η Ccorr,∀i:Fin N,
        let δ:=Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
        let U:=fun x:Plane=>d.sumU x+a.φ x
        let V:=fun x:Plane=>d.sumV x+a.ψ x
        ∀xU xV:Plane,‖xU-d.ξ i‖ < δ→‖xV-d.ξ i‖ < δ→
        fderiv ℝ U xU=0→fderiv ℝ V xV=0→
        ActualFineScaleHeightAt d a ρs C i xU xV := by
  obtain ⟨Pm,Cm,hPm,hCm,hmatch⟩:=actual_background_scale_shape hΩ hb hg hk₀ hk hK hsub
  obtain ⟨Ph,Ch,hPh,hCh,hheight⟩:=actual_peak_heights_fine_expansion hΩ hb hg hholder hα₀ hα₀1
    hJ hk₀ hk hm hρ hH hCg hCr hK hsub hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ hnear hone hcut hCcorr
  obtain ⟨ρs,Px,hρs,hρsρ,hPx,hmax⟩:=actual_critical_peaks_are_whole_core_maxima hΩ hb hg hholder hα₀ hα₀1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ hnear hone hcut hCcorr
  refine ⟨ρs,Pm+Ph+Px,Cm+Ch,hρs,hρsρ,by positivity,by positivity,?_⟩
  intro d hp htube a i δ U V xU xV hxU hxV hcU hcV
  have hpM:Pm ≤ d.p:=by linarith
  have hpH:Ph ≤ d.p:=by linarith
  have hpX:Px ≤ d.p:=by linarith
  have hm0:=hmatch ρ H Cg Cr m d hpM htube i
  have hm1:=hmax d hpX a i
  have hmaxU:=hm1.2.1 xU hxU hcU
  have hmaxV:=hm1.2.2 xV hxV hcV
  have hcenU:U (d.ξ i) ≤ U xU:=hmaxU (mem_closedBall_self hρs.le)
  have hcenV:V (d.ξ i) ≤ V xV:=hmaxV (mem_closedBall_self hρs.le)
  have hheight0:=hheight d hpH htube a i xU xV hxU.le hxV.le hcenU hcenV
  have hp0:0 < d.p:=zero_lt_one.trans d.hp
  have hdiv:Cm/d.p ≤ (Cm+Ch)/d.p:=div_le_div_of_nonneg_right (by linarith) hp0.le
  have hdiv2:Cm/d.p^2 ≤ (Cm+Ch)/d.p^2:=div_le_div_of_nonneg_right (by linarith) (sq_nonneg d.p)
  refine ⟨hmaxU,hmaxV,hm1.1,hm0.1.trans hdiv,?_,hm0.2.2.trans hdiv2,?_⟩
  · simpa only [add_assoc] using hm0.2.1.trans hdiv
  · exact hheight0.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : Ch ≤ Cm+Ch) (sq_nonneg (Real.log d.p)))
      (sq_nonneg d.p))

end PlanarArxiv.Construction
