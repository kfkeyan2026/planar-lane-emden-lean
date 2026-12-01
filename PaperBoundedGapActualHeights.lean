import PaperFineScaleData
import BoundedGapHeightTransfer
import BoundedGapActualConstants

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

/-- A single geometric bound for all the actual interaction values on the
prescribed compact configuration set, including an empty index set. -/
theorem canonical_configuration_phi_bound {N:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {K:Set (Fin N→Plane)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N Ω) :
    ∃B:ℝ,0<B ∧ ∀ξ∈K,∀i:Fin N,
      |configurationPhi (canonicalRobin hΩ hb hg)
        (fun x y=>canonicalGreen hΩ hb hg (x,y)) ξ i|≤B := by
  let F:=fun ξ:Fin N→Plane=>fun i:Fin N=>configurationPhi (canonicalRobin hΩ hb hg)
    (fun x y=>canonicalGreen hΩ hb hg (x,y)) ξ i
  have hc:ContinuousOn F K:=by
    apply continuousOn_pi.mpr
    intro i ξ hξ
    have hξa:=hsub hξ
    have hphi:ContDiffAt ℝ 1 (fun β=>configurationPhi (canonicalRobin hΩ hb hg)
        (fun x y=>canonicalGreen hΩ hb hg (x,y)) β i) ξ:=by
      apply configurationPhi_contDiffAt
      · intro j
        exact ((canonicalRobin_contDiffOn_one hΩ hb hg) (ξ j) (hξa.1 j)).contDiffAt
          (hΩ.mem_nhds (hξa.1 j))
      · intro j k hjk
        exact (canonicalGreen_contDiffAt hΩ hb hg (hξa.1 j) (hξa.1 k)
          (hξa.2 j k hjk)).of_le (by norm_num)
    exact hphi.continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuousOn hc
  refine ⟨|B|+1,by positivity,?_⟩
  intro ξ hξ i
  have hh:‖F ξ i‖≤‖F ξ‖:=norm_le_pi_norm (F ξ) i
  exact hh.trans ((hB ξ hξ).trans (by linarith [le_abs_self B]))

/-- The same physical peaks occurring in the proved fine-scale data have
the two literal bounded-gap height expansions. No peak is reselected and
the actual scalar matching constants have already been computed. -/
theorem actual_fine_scale_height_bounded_gap {N:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {K:Set (Fin N→Plane)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N Ω)
    {Θ Cfine:ℝ} (hΘ:0≤Θ) (hCfine:0≤Cfine) :
    ∃P C:ℝ,0<P ∧ 0<C ∧ ∀{k₀ k₁ ρ H Cg Cr m η Ccorr:ℝ} {χ:ℝ→ℝ},
      ∀d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,
      ∀a:ActualNonlinearCorrection d χ η Ccorr,
      ∀ρ₀ θ:ℝ,P≤d.p→|θ|≤Θ→d.κ=1+θ/d.p→
      ∀i:Fin N,∀xU xV:Plane,ActualFineScaleHeightAt d a ρ₀ Cfine i xU xV→
        let Φ:=configurationPhi (canonicalRobin hΩ hb hg)
          (fun x y=>canonicalGreen hΩ hb hg (x,y)) d.ξ i
        |(d.sumU xU+a.φ xU)/Real.exp (1/2)-
            (1+(-Real.log d.p+4*Real.pi*Φ+3*Real.log 2+2-θ/4)/d.p)|+
        |(d.sumV xV+a.ψ xV)/Real.exp (1/2)-
            (1+(-Real.log d.p+4*Real.pi*Φ+3*Real.log 2+2+θ/4)/d.p)|
          ≤C*(Real.log d.p)^2/d.p^2 := by
  obtain ⟨B,hB,hΦ⟩:=canonical_configuration_phi_bound hΩ hb hg hK hsub
  obtain ⟨C,hC,htransfer⟩:=fine_heights_to_signed_gap hΘ hB.le hCfine
  refine ⟨Real.exp 1+2*Θ+1,C,by positivity,hC,?_⟩
  intro k₀ k₁ ρ H Cg Cr m η Ccorr χ d a ρ₀ θ hp hθ hκ i xU xV hFine Φ
  have hpE:Real.exp 1≤d.p:=by linarith
  have hpΘ:2*Θ≤d.p:=by linarith [Real.exp_pos (1:ℝ)]
  have hF:=hFine.2.2.2.2.2.2
  have hF':|(d.sumU xU+a.φ xU)/Real.exp (1/(1+d.κ))-
        (1+(-Real.log d.p+2*concentrationRate d.κ+4*Real.pi*Φ+
          2*radialLambda d.κ+massRatioParameter globalSolution d.κ)/(d.κ*d.p))|+
      |(d.sumV xV+a.ψ xV)/Real.exp (d.κ/(1+d.κ))-
        (1+(-Real.log d.p-Real.log d.κ+2*concentrationRate d.κ/d.κ+
          4*Real.pi*Φ+2*radialLambda d.κ)/d.p)|≤Cfine*(Real.log d.p)^2/d.p^2:=by
    convert hF using 1
    congr 2 <;> ring
  have hh:=htransfer d.p θ Φ (d.sumU xU+a.φ xU) (d.sumV xV+a.ψ xV)
    hpE hpΘ hθ (hΦ d.ξ d.hξ i) (by simpa only [←hκ] using hF')
  have he:2*radialLambda 1+1/2=3*Real.log 2+2:=by
    rw [actual_scalar_matching_constants.1]
    ring
  have heU:-Real.log d.p+4*Real.pi*Φ+2*radialLambda 1+1/2-θ/4=
      -Real.log d.p+4*Real.pi*Φ+3*Real.log 2+2-θ/4:=by linarith
  have heV:-Real.log d.p+4*Real.pi*Φ+2*radialLambda 1+1/2+θ/4=
      -Real.log d.p+4*Real.pi*Φ+3*Real.log 2+2+θ/4:=by linarith
  simpa only [heU,heV] using hh

end PlanarArxiv.Construction
