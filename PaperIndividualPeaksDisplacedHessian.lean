import IndividualPeaksDisplacedHessian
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

theorem actual_normalized_hessian_at_displaced_points {N:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀:0 < α₀) (hα₀1:α₀ < 1)
    {k₀ k₁ m l u ρ H Cg Cr σ η C₀ D:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N→Plane)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone:∀s,0 ≤ s→s ≤ ρ→χ s=1) (hcut:∀s,3*ρ ≤ s→χ s=0)
    (hC₀:0 < C₀) (hD:0 < D) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      ∀a:ActualNonlinearCorrection d χ η C₀,∀i:Fin N,
        let L:=d.p*concentrationRate d.κ+(d.z i).1
        let δ:=Real.exp (-L)
        let A:=amplitudeU d.p (d.κ*d.p) L
        let B:=amplitudeV d.p (d.κ*d.p) L
        let ε:=Real.exp (-(d.p*concentrationRate d.κ))
        let s:=massRatioParameter globalSolution d.κ
        let f:=fun y:Plane=>(d.κ*d.p)*((d.sumU (d.ξ i+δ•y)+a.φ (d.ξ i+δ•y))/A-1)
        let g:=fun y:Plane=>d.p*((d.sumV (d.ξ i+δ•y)+a.ψ (d.ξ i+δ•y))/B-1)
        ∀yU yV:Plane,‖yU‖ ≤ D*d.p*ε^η→‖yV‖ ≤ D*d.p*ε^η→
          ‖fderiv ℝ (fderiv ℝ f) yU-(-(1:ℝ)/2) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ)‖+
          ‖fderiv ℝ (fderiv ℝ g) yV-(-Real.exp s/2) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ)‖ ≤ C/d.p := by
  obtain ⟨Pe,Ce,hPe,hCe,herr⟩:=actual_normalized_hessian_center_error
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hC₀ (by norm_num : (0:ℝ)<1)
  let lam0:=k₀/(2*(1+k₁))
  have hlam:0<lam0:=(concentrationRate_compact_bounds hk₀ (show k₀∈Icc k₀ k₁ from ⟨le_rfl,hk⟩)).1
  let T:=(1/(lam0*(η/2)))^2
  have hT:0<T:=by dsimp [T]; positivity
  let B₀:=D*T
  have hB₀:0<B₀:=mul_pos hD hT
  refine ⟨Pe+B₀+1,2*Ce+10*Real.exp u*B₀^2,by positivity,by positivity,?_⟩
  intro d hp a i L δ A B ε s f g yU yV hU hV
  have hp0:0<d.p:=lt_trans zero_lt_one d.hp
  have hp1:1≤d.p:=d.hp.le
  have hbp:B₀≤d.p:=by linarith
  have hrate:=scaled_exponential_power_reciprocal hp0 hlam
    (concentrationRate_compact_bounds hk₀ d.hκ).2.1 hη
  change d.p*ε^η≤T/d.p at hrate
  have hbound:D*d.p*ε^η≤B₀/d.p:=by
    calc
      D*d.p*ε^η=D*(d.p*ε^η):=by ring
      _≤D*(T/d.p):=mul_le_mul_of_nonneg_left hrate hD.le
      _=B₀/d.p:=by dsimp [B₀]; ring
  have hu:‖yU‖≤B₀/d.p:=hU.trans hbound
  have hv:‖yV‖≤B₀/d.p:=hV.trans hbound
  have hB1:B₀/d.p≤1:=(div_le_one hp0).mpr hbp
  have hqu:‖yU‖^2≤B₀^2/d.p:=by
    have hsq:=pow_le_pow_left₀ (norm_nonneg yU) hu 2
    have hp2:d.p≤d.p^2:=by nlinarith
    have hh:=div_le_div_of_nonneg_left (sq_nonneg B₀) hp0 hp2
    rw [div_pow] at hsq
    exact hsq.trans hh
  have hqv:‖yV‖^2≤B₀^2/d.p:=by
    have hsq:=pow_le_pow_left₀ (norm_nonneg yV) hv 2
    have hp2:d.p≤d.p^2:=by nlinarith
    have hh:=div_le_div_of_nonneg_left (sq_nonneg B₀) hp0 hp2
    rw [div_pow] at hsq
    exact hsq.trans hh
  have he:=herr d (by linarith) a i
  have heu:=he.2.2.2 yU (by simpa only [mem_closedBall,dist_zero_right] using hu.trans hB1)
  have hev:=he.2.2.2 yV (by simpa only [mem_closedBall,dist_zero_right] using hv.trans hB1)
  have hju:‖fderiv ℝ (fderiv ℝ f) yU-(-(1:ℝ)/2) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ)‖≤Ce/d.p+5*Real.exp u*‖yU‖^2:=by
    linarith [norm_nonneg (fderiv ℝ (fderiv ℝ g) yU-(-Real.exp s/2) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ))]
  have hjv:‖fderiv ℝ (fderiv ℝ g) yV-(-Real.exp s/2) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ)‖≤Ce/d.p+5*Real.exp u*‖yV‖^2:=by
    linarith [norm_nonneg (fderiv ℝ (fderiv ℝ f) yV-(-(1:ℝ)/2) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ))]
  calc
    _≤2*(Ce/d.p)+10*Real.exp u*(B₀^2/d.p):=by
      nlinarith only [hju,hjv,
        mul_le_mul_of_nonneg_left hqu (show 0≤Real.exp u by positivity),
        mul_le_mul_of_nonneg_left hqv (show 0≤Real.exp u by positivity)]
    _=(2*Ce+10*Real.exp u*B₀^2)/d.p:=by ring

end PlanarArxiv.Construction
