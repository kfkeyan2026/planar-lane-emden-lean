import IndividualPeaksActualEntireC2
import PaperIndividualPeaksSharpInnerError
import IndividualPeaksEntireHessian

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

theorem actual_total_entire_profile_inner_C2_rate {N:ℕ} {Ω:Set E}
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
        let sol:=globalSolution (massRatioParameter globalSolution d.κ)
        let eU:=fun y:E=>(d.κ*d.p)*((d.sumU (d.ξ i+δ•y)+a.φ (d.ξ i+δ•y))/A-1)-sol.u ‖y‖
        let eV:=fun y:E=>d.p*((d.sumV (d.ξ i+δ•y)+a.ψ (d.ξ i+δ•y))/B-1)-sol.v ‖y‖
        MapsTo (fun y:E=>d.ξ i+δ•y) (ball 0 (2*R)) Ω ∧
        ContDiffOn ℝ 2 eU (ball 0 (2*R)) ∧ ContDiffOn ℝ 2 eV (ball 0 (2*R)) ∧
        ∀y∈closedBall (0:E) R,∀n:ℕ,n ≤ 2→
          ‖iteratedFDeriv ℝ n eU y‖+‖iteratedFDeriv ℝ n eV y‖ ≤
            C/d.p := by
  obtain ⟨Pe,Ce,hPe,hCe,herr⟩:=actual_total_finite_profile_sharp_inner_error
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hC₀ hR
  obtain ⟨Pf,Cf,hPf,hCf,hprof⟩:=actual_matched_profile_C2_rate hJ hk₀ hk hH hR.le
  let lam0:=k₀/(2*(1+k₁))
  have hlam:0<lam0:=(concentrationRate_compact_bounds hk₀ (show k₀∈Icc k₀ k₁ from ⟨le_rfl,hk⟩)).1
  let D:=(1/(lam0*(η/2)))^2
  have hD:0<D:=by dsimp [D]; positivity
  refine ⟨Pe+Pf,Ce*D+Cf,by positivity,by positivity,?_⟩
  intro d hp a i L δ A B sol eU eV
  let ε:=Real.exp (-(d.p*concentrationRate d.κ))
  have he:=herr d (by linarith) a i
  have hf:=hprof d.p d.κ (d.z i).2 (by linarith) d.hκ (d.hz i).2 d.hp d.hq
  let fin:=matchedProfile d.p d.κ (d.z i).2 d.hp d.hq
  let rU:=fun y:E=>(d.κ*d.p)*((d.sumU (d.ξ i+δ•y)+a.φ (d.ξ i+δ•y))/A-1)-fin.u ‖y‖
  let rV:=fun y:E=>d.p*((d.sumV (d.ξ i+δ•y)+a.ψ (d.ξ i+δ•y))/B-1)-fin.v ‖y‖
  let tU:=fun y:E=>fin.u ‖y‖-sol.u ‖y‖
  let tV:=fun y:E=>fin.v ‖y‖-sol.v ‖y‖
  have hru:ContDiffOn ℝ 2 rU (ball 0 (2*R)):=he.2.1
  have hrv:ContDiffOn ℝ 2 rV (ball 0 (2*R)):=he.2.2.1
  have htu:ContDiff ℝ 2 tU:=hf.1
  have htv:ContDiff ℝ 2 tV:=hf.2.1
  have heu:eU=(fun y=>rU y+tU y):=by funext y; dsimp [eU,rU,tU]; ring
  have hev:eV=(fun y=>rV y+tV y):=by funext y; dsimp [eV,rV,tV]; ring
  rw [heu,hev]
  refine ⟨he.1,hru.add htu.contDiffOn,hrv.add htv.contDiffOn,?_⟩
  intro y hy n hn
  have hy2:y∈ball (0:E) (2*R):=closedBall_subset_ball (by linarith) hy
  have hn':(n:ℕ∞ω)≤2:=by exact_mod_cast hn
  rw [fun_iteratedFDeriv_add_apply ((hru.contDiffAt (isOpen_ball.mem_nhds hy2)).of_le hn') (htu.contDiffAt.of_le hn'),
    fun_iteratedFDeriv_add_apply ((hrv.contDiffAt (isOpen_ball.mem_nhds hy2)).of_le hn') (htv.contDiffAt.of_le hn')]
  have her:=he.2.2.2 y hy n hn
  have hfr:=hf.2.2 y (by simpa only [mem_closedBall,dist_zero_right] using hy) n hn
  change ‖iteratedFDeriv ℝ n rU y‖+‖iteratedFDeriv ℝ n rV y‖≤Ce*d.p*ε^η at her
  change ‖iteratedFDeriv ℝ n tU y‖+‖iteratedFDeriv ℝ n tV y‖≤Cf/d.p at hfr
  have hrate:=scaled_exponential_power_reciprocal (lt_trans zero_lt_one d.hp) hlam
    (concentrationRate_compact_bounds hk₀ d.hκ).2.1 hη
  change d.p*ε^η≤D/d.p at hrate
  have hsmall:Ce*d.p*ε^η≤Ce*D/d.p:=by
    calc
      Ce*d.p*ε^η=Ce*(d.p*ε^η):=by ring
      _≤Ce*(D/d.p):=mul_le_mul_of_nonneg_left hrate hCe.le
      _=Ce*D/d.p:=by ring
  calc
    _≤Ce*D/d.p+Cf/d.p:=by
      linarith [norm_add_le (iteratedFDeriv ℝ n rU y) (iteratedFDeriv ℝ n tU y),
        norm_add_le (iteratedFDeriv ℝ n rV y) (iteratedFDeriv ℝ n tV y)]
    _=(Ce*D+Cf)/d.p:=by ring

end PlanarArxiv.Construction
