import PaperSelectedRefinedCore
import PaperBoundedGapActualHeights
import BoundedGapScaleTransfer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.FineScales RadialPower.IndividualPeaks RadialPower.BoundedGap
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open Set Filter Metric RadialShooting
open scoped Topology ContDiff NNReal
namespace PlanarArxiv.Construction
open ReducedEquations NonlinearFixedPoint LinearInverse ProjectionCell Matching Geometric
  MatchingGreen TransportCorrection ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The literal physical scale and both whole-open-core maximum values,
with uniform errors for a signed exponent difference. -/
def ActualBoundedGapBounds {N:ℕ} {Ω:Set Plane} {hΩ:IsOpen Ω}
    {hb:Bornology.IsBounded Ω} {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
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

/-- Signed-gap transfer for the same actual physical peaks and matching
scale. All scalar constants are evaluated at the genuine symmetric profile. -/
theorem actual_bounded_gap_of_fine_scales {N:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {K:Set (Fin N→Plane)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    {Θ Cf:ℝ} (hΘ:0≤Θ) (hCf:0≤Cf) :
    ∃P C:ℝ,0<P ∧ 0<C ∧ ∀{k₀ k₁ ρ H Cg Cr m η Ccorr:ℝ} {χ:ℝ→ℝ},
      ∀d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,
      ∀a:ActualNonlinearCorrection d χ η Ccorr,∀ρ₀ θ:ℝ,
      P≤d.p→|θ|≤Θ→d.κ=1+θ/d.p→ActualFineScalesBounds d a ρ₀ Cf→
        ActualBoundedGapBounds d a ρ₀ θ C := by
  obtain ⟨Cr,hCr,hRadial⟩:=signed_gap_actual_radial_constants
  obtain ⟨PH,CH,hPH,hCH,hHeight⟩:=actual_fine_scale_height_bounded_gap hΩ hb hg hK hsub hΘ hCf
  let C:=CH+Cf+Cr*Θ+Θ^2/8+1
  have hC:0<C:=by dsimp [C]; positivity
  have hCP:Cf+Cr*Θ+Θ^2/8≤C:=by dsimp [C]; linarith
  have hCHC:CH≤C:=by
    dsimp [C]
    linarith [mul_nonneg hCr.le hΘ, sq_nonneg Θ]
  refine ⟨PH+2*Θ+1,C,by positivity,hC,?_⟩
  intro k₀ k₁ ρ H Cg Cr₀ m η Ccorr χ d a ρ₀ θ hp hθ hκ hfine i U V Φ
  have hpH:PH≤d.p:=by linarith
  have hpΘ:2*Θ≤d.p:=by linarith
  have hp0:0<d.p:=zero_lt_one.trans d.hp
  obtain ⟨xU,xV,hpeakU,hpeakV,hmaxU,hmaxV,hsupU,hsupV,hdata⟩:=hfine i
  refine ⟨xU,xV,hpeakU,hpeakV,hmaxU,hmaxV,hsupU,hsupV,?_,?_⟩
  · have hradial:=hRadial d.p θ Θ hp0 hΘ hθ hpΘ
    have hlambda:|radialLambda (1+θ/d.p)-((3/2:ℝ)*Real.log 2+3/4)|≤Cr*Θ/d.p:=by
      linarith [abs_nonneg (massRatioParameter globalSolution (1+θ/d.p))]
    have hell:|(d.z i).1-(2*Real.pi*Φ+radialLambda (1+θ/d.p))|≤Cf/d.p:=by
      simpa only [←hκ] using hdata.2.2.2.1
    obtain ⟨e,he,hscale⟩:=signed_gap_scale_transfer hp0 hΘ hθ hpΘ hell hlambda
    refine ⟨e,he.trans (div_le_div_of_nonneg_right hCP hp0.le),?_⟩
    rw [←hκ] at hscale
    convert hscale using 1
    congr 2
    ring
  · exact (hHeight d a ρ₀ θ hpH hθ hκ i xU xV hdata).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCHC (sq_nonneg (Real.log d.p))) (sq_nonneg d.p))

/-- A single already constructed family covers every bounded signed gap.
The original family and core radius are chosen before the gap bound. -/
def SelectedBoundedGapBounds {N:ℕ} {Ω:Set Plane} {hΩ:IsOpen Ω}
    {hb:Bornology.IsBounded Ω} {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {ρ H Cg m η M Cc P₀:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→Plane)}
    (hχ:Continuous χ)
    (A:(p:ℝ)→P₀≤p→ActualReducedFamily hΩ hb hg (1/2) (3/2) ρ H Cg m η M Cc p χ K)
    (Ξ:(p:ℝ)→P₀≤p→Icc (1/2:ℝ) (3/2)→K) : Prop :=
  ∃ρ₀:ℝ,0<ρ₀ ∧ ρ₀≤ρ/2 ∧ ∀Θ:ℝ,0≤Θ→∃Q C:ℝ,P₀≤Q ∧ 0<Q ∧ 0<C ∧
    ∀p (hp:P₀≤p),Q≤p→∀θ:ℝ,|θ|≤Θ→
      ∃κ:Icc (1/2:ℝ) (3/2),(κ:ℝ)=1+θ/p ∧
        let t:=(κ,Ξ p hp κ)
        let d:=(A p hp).d t
        let a:=(A p hp).toCorrection hχ t
        d.κ*d.p=p+θ ∧ ActualBoundedGapBounds d a ρ₀ θ C

theorem selected_bounded_gap_of_refined {N:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {K:Set (Fin N→Plane)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    {ρ H Cg m η M Cc P₀:ℝ} {χ:ℝ→ℝ} (hχ:Continuous χ)
    (A:(p:ℝ)→P₀≤p→ActualReducedFamily hΩ hb hg (1/2) (3/2) ρ H Cg m η M Cc p χ K)
    (Ξ:(p:ℝ)→P₀≤p→Icc (1/2:ℝ) (3/2)→K)
    (hfine:SelectedRefinedCoreBounds hχ A Ξ) : SelectedBoundedGapBounds hχ A Ξ := by
  obtain ⟨ρ₀,PF,Cp,Ch,Cf,hρ₀,hρ₀ρ,hPFbase,hPF,_hCp,_hCh,hCf,hfine⟩:=hfine
  refine ⟨ρ₀,hρ₀,hρ₀ρ,?_⟩
  intro Θ hΘ
  obtain ⟨PH,CH,hPH,hCH,hGap⟩:=actual_bounded_gap_of_fine_scales hΩ hb hg hK hsub hΘ hCf.le
  refine ⟨PF+PH+2*Θ+1,CH,by linarith,by positivity,hCH,?_⟩
  intro p hp hlarge θ hθ
  have hpF:PF≤p:=by linarith
  have hpH:PH≤p:=by linarith
  have hpΘ:2*Θ≤p:=by linarith
  have hp0:0<p:=hPF.trans_le hpF
  have hκ:=signed_gap_leading_rates hp0 hΘ hθ hpΘ
  let κ:Icc (1/2:ℝ) (3/2):=⟨1+θ/p,hκ.1,hκ.2.1⟩
  refine ⟨κ,rfl,?_⟩
  let t:=(κ,Ξ p hp κ)
  let d:=(A p hp).d t
  let a:=(A p hp).toCorrection hχ t
  have hdp:d.p=p:=(A p hp).hdp t
  have hdk:d.κ=1+θ/d.p:=by rw [hdp]; exact (A p hp).hdk t
  refine ⟨?_,hGap d a ρ₀ θ (by rw [hdp]; exact hpH) hθ hdk (hfine p hp hpF κ).2⟩
  rw [hdk,hdp]
  field_simp [ne_of_gt hp0]

end PlanarArxiv.Construction
