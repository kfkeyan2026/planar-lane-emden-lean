import IndividualPeaksActualNegativeHessian
import PaperIndividualPeaksActualHessianError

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

theorem actual_normalized_inner_negative_hessian {N:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀:0 < α₀) (hα₀1:α₀ < 1)
    {k₀ k₁ m l u ρ H Cg Cr σ η C₀:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N→Plane)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone:∀s,0 ≤ s→s ≤ ρ→χ s=1) (hcut:∀s,3*ρ ≤ s→χ s=0)
    (hC₀:0 < C₀) :
    ∃r c P:ℝ,0 < r ∧ r ≤ 1 ∧ 0 < c ∧ 0 < P ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      ∀a:ActualNonlinearCorrection d χ η C₀,∀i:Fin N,
        let L:=d.p*concentrationRate d.κ+(d.z i).1
        let δ:=Real.exp (-L)
        let A:=amplitudeU d.p (d.κ*d.p) L
        let B:=amplitudeV d.p (d.κ*d.p) L
        let f:=fun y:Plane=> (d.κ*d.p)*((d.sumU (d.ξ i+δ•y)+a.φ (d.ξ i+δ•y))/A-1)
        let g:=fun y:Plane=> d.p*((d.sumV (d.ξ i+δ•y)+a.ψ (d.ξ i+δ•y))/B-1)
        MapsTo (fun y:Plane=> d.ξ i+δ•y) (ball 0 (2*r)) Ω ∧
        ContDiffOn ℝ 2 f (ball 0 (2*r)) ∧ ContDiffOn ℝ 2 g (ball 0 (2*r)) ∧
        ∀y∈closedBall (0:Plane) r,∀v:Plane,
          (fderiv ℝ (fderiv ℝ f) y v) v ≤ -c*‖v‖^2 ∧
          (fderiv ℝ (fderiv ℝ g) y v) v ≤ -c*‖v‖^2 := by
  let c:=min 1 (Real.exp l)/4
  have hc:0 < c:=div_pos (lt_min (by norm_num) (Real.exp_pos _)) (by norm_num)
  have hc1:c ≤ 1/4:=div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hcl:c ≤ Real.exp l/4:=div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let r:=min 1 (c/(10*(Real.exp u+1)))
  have hr:0 < r:=lt_min (by norm_num) (by positivity)
  have hr1:r ≤ 1:=min_le_left _ _
  have hrc:r ≤ c/(10*(Real.exp u+1)):=min_le_right _ _
  have hrc':r*(10*(Real.exp u+1)) ≤ c:=(le_div_iff₀ (by positivity)).mp hrc
  have hsmall:5*Real.exp u*r^2 ≤ c/2:=by
    have hr2:r^2 ≤ r:=by nlinarith
    have hh:=mul_le_mul_of_nonneg_left hr2 (show 0 ≤ Real.exp u by positivity)
    nlinarith only [hh,hrc',hr.le]
  obtain ⟨Pe,C,hPe,hC,herr⟩:=actual_normalized_hessian_center_error
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hC₀ hr
  refine ⟨r,c,Pe+2*C/c,hr,hr1,hc,by positivity,?_⟩
  intro d hp a i L δ A B f g
  have hdiv:0 < 2*C/c:=by positivity
  have hpE:Pe ≤ d.p:=by linarith
  have he:=herr d hpE a i
  have hp0:0 < d.p:=lt_trans zero_lt_one d.hp
  have hCp:C/d.p ≤ c/2:=by
    have hpc:2*C/c ≤ d.p:=by linarith
    have hh:2*C ≤ d.p*c:=(div_le_iff₀ hc).mp hpc
    exact (div_le_iff₀ hp0).mpr (by nlinarith)
  refine ⟨he.1,he.2.1,he.2.2.1,?_⟩
  intro y hy v
  let s:=massRatioParameter globalSolution d.κ
  have hs:l ≤ s:=(hJ.contains d.κ d.hκ).1.le
  have hnorm:‖y‖ ≤ r:=by simpa only [mem_closedBall,dist_zero_right] using hy
  have hy2:‖y‖^2 ≤ r^2:=pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hj:=he.2.2.2 y hy
  have hb: C/d.p+5*Real.exp u*‖y‖^2 ≤ c:=by
    have hh:=mul_le_mul_of_nonneg_left hy2 (show 0 ≤ 5*Real.exp u by positivity)
    linarith
  have hju:‖fderiv ℝ (fderiv ℝ f) y-(-(1:ℝ)/2) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ)‖ ≤ c:=by
    linarith [norm_nonneg (fderiv ℝ (fderiv ℝ g) y-(-Real.exp s/2) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ))]
  have hjv:‖fderiv ℝ (fderiv ℝ g) y-(-Real.exp s/2) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ)‖ ≤ c:=by
    linarith [norm_nonneg (fderiv ℝ (fderiv ℝ f) y-(-(1:ℝ)/2) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ))]
  constructor
  · apply hessian_negative_of_operator_error (b:=(1:ℝ)/2) (by linarith) _ v
    simpa only [neg_div] using hju
  · apply hessian_negative_of_operator_error (b:=Real.exp s/2) (by
      have hh:=Real.exp_le_exp.mpr hs
      linarith) _ v
    simpa only [neg_div] using hjv

end PlanarArxiv.Construction
