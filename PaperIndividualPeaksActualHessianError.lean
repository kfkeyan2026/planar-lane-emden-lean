import IndividualPeaksActualHessianError
import PaperIndividualPeaksActualEntireC2
import IndividualPeaksHessianPerturbation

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
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem actual_normalized_hessian_center_error {N:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀:0 < α₀) (hα₀1:α₀ < 1)
    {k₀ k₁ m l u ρ H Cg Cr σ η C₀ R:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N→Plane)} (hK:IsCompact K)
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
        let s:=massRatioParameter globalSolution d.κ
        let f:=fun y:Plane=>(d.κ*d.p)*((d.sumU (d.ξ i+δ•y)+a.φ (d.ξ i+δ•y))/A-1)
        let g:=fun y:Plane=>d.p*((d.sumV (d.ξ i+δ•y)+a.ψ (d.ξ i+δ•y))/B-1)
        MapsTo (fun y:Plane=>d.ξ i+δ•y) (ball 0 (2*R)) Ω ∧
        ContDiffOn ℝ 2 f (ball 0 (2*R)) ∧ ContDiffOn ℝ 2 g (ball 0 (2*R)) ∧
        ∀y∈closedBall (0:Plane) R,
          ‖fderiv ℝ (fderiv ℝ f) y-(-(1:ℝ)/2) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ)‖+
          ‖fderiv ℝ (fderiv ℝ g) y-(-Real.exp s/2) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ)‖ ≤
            C/d.p+5*Real.exp u*‖y‖^2 := by
  obtain ⟨P,C,hP,hC,herr⟩:=actual_total_entire_profile_inner_C2_rate
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hC₀ hR
  refine ⟨P,C,hP,hC,?_⟩
  intro d hp a i L δ A B s f g
  have he:=herr d hp a i
  let sol:=globalSolution s
  have hs:s≤u:=(hJ.contains d.κ d.hκ).2.le
  have hpj:=entire_profile_center_hessian sol hs
  have hu:ContDiff ℝ 2 (fun y:Plane=>sol.u ‖y‖):=hpj.1
  have hv:ContDiff ℝ 2 (fun y:Plane=>sol.v ‖y‖):=hpj.2.1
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
  refine ⟨he.1,hf,hg,?_⟩
  intro y hy
  have hy2:y∈ball (0:Plane) (2*R):=closedBall_subset_ball (by linarith) hy
  have heu:=hessian_difference_le_second_error (hf.contDiffAt (isOpen_ball.mem_nhds hy2)) hu.contDiffAt
  have hev:=hessian_difference_le_second_error (hg.contDiffAt (isOpen_ball.mem_nhds hy2)) hv.contDiffAt
  have hb:=he.2.2.2 y hy 2 (by norm_num)
  have ht:=hpj.2.2 y
  have htu:=norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (fderiv ℝ f) y) (fderiv ℝ (fderiv ℝ (fun y:Plane=>sol.u ‖y‖)) y)
    ((-(1:ℝ)/2) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ))
  have htv:=norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (fderiv ℝ g) y) (fderiv ℝ (fderiv ℝ (fun y:Plane=>sol.v ‖y‖)) y)
    ((-Real.exp s/2) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ))
  linarith only [heu,hev,hb,ht,htu,htv]

end PlanarArxiv.Construction
