import IndividualPeaksActualNegativeHessian
import IndividualPeaksCenterGradient
import IndividualPeaksCriticalExistence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric RadialShooting
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.IndividualPeaks
open ReducedEquations NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A genuine strict inner maximum, with the exact ordinary derivatives. -/
structure InnerCriticalPeak (f:Plane→ℝ) (r:ℝ) (x:Plane) : Prop where
  mem_ball : x∈ball (0:Plane) r
  critical : fderiv ℝ f x=0
  maximal : IsMaxOn f (closedBall (0:Plane) r) x
  strict : ∀y∈closedBall (0:Plane) r,y≠x→f y < f x
  strict_local : ∀ᶠy in 𝓝[≠] x,f y < f x
  unique : ∀y∈closedBall (0:Plane) r,fderiv ℝ f y=0→y=x
  nondegenerate : Function.Injective (fderiv ℝ (fderiv ℝ f) x)
  center_le : f 0 ≤ f x

theorem actual_normalized_inner_peaks {N:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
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
    ∃r c P C:ℝ,0 < r ∧ r ≤ 1 ∧ 0 < c ∧ 0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      ∀a:ActualNonlinearCorrection d χ η C₀,∀i:Fin N,
        let L:=d.p*concentrationRate d.κ+(d.z i).1
        let δ:=Real.exp (-L)
        let A:=amplitudeU d.p (d.κ*d.p) L
        let B:=amplitudeV d.p (d.κ*d.p) L
        let ε:=Real.exp (-(d.p*concentrationRate d.κ))
        let f:=fun y:Plane=> (d.κ*d.p)*((d.sumU (d.ξ i+δ•y)+a.φ (d.ξ i+δ•y))/A-1)
        let g:=fun y:Plane=> d.p*((d.sumV (d.ξ i+δ•y)+a.ψ (d.ξ i+δ•y))/B-1)
        MapsTo (fun y:Plane=> d.ξ i+δ•y) (ball 0 (2*r)) Ω ∧
        ContDiffOn ℝ 2 f (ball 0 (2*r)) ∧ ContDiffOn ℝ 2 g (ball 0 (2*r)) ∧
        (∀y∈closedBall (0:Plane) r,∀v:Plane,
          (fderiv ℝ (fderiv ℝ f) y v) v ≤ -c*‖v‖^2 ∧
          (fderiv ℝ (fderiv ℝ g) y v) v ≤ -c*‖v‖^2) ∧
        ∃yU yV:Plane,InnerCriticalPeak f r yU ∧ InnerCriticalPeak g r yV ∧
          ‖yU‖+‖yV‖ ≤ C*d.p*ε^η := by
  obtain ⟨r,c,Pe,hr,hr1,hc,hPe,he⟩:=actual_normalized_inner_negative_hessian
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hC₀
  obtain ⟨Pg,Cg₀,hPg,hCg₀,hgrad⟩:=actual_normalized_center_gradient
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hC₀ hr
  let lam0:=k₀/(2*(1+k₁))
  have hlam:0 < lam0:=(concentrationRate_compact_bounds hk₀
    (show k₀∈Icc k₀ k₁ from ⟨le_rfl,hk⟩)).1
  let T:=(1/(lam0*(η/2)))^2
  have hT:0 < T:=by dsimp [T]; positivity
  let P:=Pe+Pg+2*Cg₀*T/(c*r)
  have hP:0 < P:=by dsimp [P]; positivity
  refine ⟨r,c,P,Cg₀/c,hr,hr1,hc,hP,div_pos hCg₀ hc,?_⟩
  intro d hp a i L δ A B ε f g
  have hp0:0 < d.p:=lt_trans zero_lt_one d.hp
  have hterm:0 ≤ 2*Cg₀*T/(c*r):=by positivity
  have hpE:Pe ≤ d.p:=by dsimp [P] at hp; linarith
  have hpG:Pg ≤ d.p:=by dsimp [P] at hp; linarith
  have hpT:2*Cg₀*T/(c*r) ≤ d.p:=by dsimp [P] at hp; linarith
  have hen:=he d hpE a i
  have hg:=hgrad d hpG a i
  have hrp:=scaled_exponential_power_reciprocal hp0 hlam
    (concentrationRate_compact_bounds hk₀ d.hκ).2.1 hη
  change d.p*ε^η ≤ T/d.p at hrp
  have hrate:Cg₀*d.p*ε^η ≤ c*r/2:=by
    calc
      Cg₀*d.p*ε^η=Cg₀*(d.p*ε^η):=by ring
      _ ≤ Cg₀*(T/d.p):=mul_le_mul_of_nonneg_left hrp hCg₀.le
      _ ≤ c*r/2:=by
        have hh:2*Cg₀*T ≤ d.p*(c*r):=(div_le_iff₀ (mul_pos hc hr)).mp hpT
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hp0).mpr
        nlinarith
  have hsmallU:‖fderiv ℝ f 0‖ ≤ c*r/2:=by
    have hh:=hg.2.2.trans hrate
    linarith [norm_nonneg (fderiv ℝ g 0)]
  have hsmallV:‖fderiv ℝ g 0‖ ≤ c*r/2:=by
    have hh:=hg.2.2.trans hrate
    linarith [norm_nonneg (fderiv ℝ f 0)]
  obtain ⟨yU,hyU,hUcrit,hUmax,hUstrict,hUlocal,hUunique,hUdist,hUinj⟩:=
    critical_exists_of_C2_negative_hessian hr hc hen.2.1
      (fun y hy v=>(hen.2.2.2 y hy v).1) hsmallU
  obtain ⟨yV,hyV,hVcrit,hVmax,hVstrict,hVlocal,hVunique,hVdist,hVinj⟩:=
    critical_exists_of_C2_negative_hessian hr hc hen.2.2.1
      (fun y hy v=>(hen.2.2.2 y hy v).2) hsmallV
  refine ⟨hen.1,hen.2.1,hen.2.2.1,hen.2.2.2,yU,yV,?_,?_,?_⟩
  · exact ⟨hyU,hUcrit,hUmax,hUstrict,hUlocal,hUunique,hUinj,
      hUmax (mem_closedBall_self hr.le)⟩
  · exact ⟨hyV,hVcrit,hVmax,hVstrict,hVlocal,hVunique,hVinj,
      hVmax (mem_closedBall_self hr.le)⟩
  · calc
      ‖yU‖+‖yV‖ ≤ ‖fderiv ℝ f 0‖/c+‖fderiv ℝ g 0‖/c:=add_le_add hUdist hVdist
      _=(‖fderiv ℝ f 0‖+‖fderiv ℝ g 0‖)/c:=by ring
      _ ≤ (Cg₀*d.p*ε^η)/c:=div_le_div_of_nonneg_right hg.2.2 hc.le
      _=(Cg₀/c)*d.p*ε^η:=by ring

end RadialPower.IndividualPeaks
