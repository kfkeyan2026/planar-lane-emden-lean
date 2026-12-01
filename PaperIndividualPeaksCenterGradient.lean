import IndividualPeaksCenterGradient
import PaperIndividualPeaksSharpInnerError
import IndividualPeaksOriginJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open RadialPower.IndividualPeaks
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric RadialShooting
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open ReducedEquations NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_normalized_center_gradient {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀:0 < α₀) (hα₀1:α₀ < 1)
    {k₀ k₁ m l u ρ H Cg Cr σ η C₀ R:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone:∀s,0 ≤ s→s ≤ ρ→χ s=1) (hcut:∀s,3*ρ ≤ s→χ s=0)
    (hC₀:0 < C₀) (hR:0 < R) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      ∀a:ActualNonlinearCorrection d χ η C₀,∀i:Fin N,
        let L:=d.p*concentrationRate d.κ+(d.z i).1
        let δ:=Real.exp (-L)
        let A:=amplitudeU d.p (d.κ*d.p) L
        let B:=amplitudeV d.p (d.κ*d.p) L
        let f:=fun y:E=>(d.κ*d.p)*((d.sumU (d.ξ i+δ•y)+a.φ (d.ξ i+δ•y))/A-1)
        let g:=fun y:E=>d.p*((d.sumV (d.ξ i+δ•y)+a.ψ (d.ξ i+δ•y))/B-1)
        ContDiffOn ℝ 2 f (ball 0 (2*R)) ∧ ContDiffOn ℝ 2 g (ball 0 (2*R)) ∧
        ‖fderiv ℝ f 0‖+‖fderiv ℝ g 0‖ ≤
          C*d.p*(Real.exp (-(d.p*concentrationRate d.κ)))^η := by
  obtain ⟨P,C,hP,hC,herr⟩:=actual_total_finite_profile_sharp_inner_error
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hC₀ hR
  refine ⟨P,C,hP,hC,?_⟩
  intro d hp a i L δ A B f g
  have he:=herr d hp a i
  let sol:=matchedProfile d.p d.κ (d.z i).2 d.hp d.hq
  obtain ⟨⟨Mu,hMu⟩,⟨Mv,hMv⟩⟩:=finitePower_source_quadratic sol d.hp d.hq
  have hu:ContDiff ℝ 2 (fun y:E=>sol.u ‖y‖):=sol.equation_u.radial_contDiff_two sol.initial_du hMu
  have hv:ContDiff ℝ 2 (fun y:E=>sol.v ‖y‖):=sol.equation_v.radial_contDiff_two sol.initial_dv hMv
  have hf:ContDiffOn ℝ 2 f (ball 0 (2*R)):=by
    have hh:=he.2.1.add hu.contDiffOn
    convert hh using 1
    funext y
    exact (sub_add_cancel _ _).symm
  have hg:ContDiffOn ℝ 2 g (ball 0 (2*R)):=by
    have hh:=he.2.2.1.add hv.contDiffOn
    convert hh using 1
    funext y
    exact (sub_add_cancel _ _).symm
  refine ⟨hf,hg,?_⟩
  have h0:(0:E)∈ball (0:E) (2*R):=mem_ball_self (by positivity)
  have hb:=he.2.2.2 0 (mem_closedBall_self hR.le) 1 (by norm_num)
  change ‖iteratedFDeriv ℝ 1 (fun y=>f y-sol.u ‖y‖) 0‖+
    ‖iteratedFDeriv ℝ 1 (fun y=>g y-sol.v ‖y‖) 0‖≤_ at hb
  have hz:=finite_profile_origin_jets sol d.hp d.hq
  rw [norm_iteratedFDeriv_one,norm_iteratedFDeriv_one,
    fderiv_fun_sub ((hf.contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt (by norm_num))
      (hu.differentiable (by norm_num) 0),
    fderiv_fun_sub ((hg.contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt (by norm_num))
      (hv.differentiable (by norm_num) 0),hz.1,hz.2.1,sub_zero,sub_zero] at hb
  exact hb

end PlanarArxiv.Construction
