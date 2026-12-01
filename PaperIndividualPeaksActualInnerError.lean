import IndividualPeaksActualInnerError
import PaperIndividualPeaksNormalizedCorrection
import PaperNonlinearNormalizedErrorSmall
import PaperCentersNormalizedBackgroundC2
import CentersMatchedProfileC2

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

theorem actual_total_finite_profile_inner_error {N:ℕ} {Ω:Set E}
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
        let ε:=Real.exp (-(d.p*concentrationRate d.κ))
        let sol:=matchedProfile d.p d.κ (d.z i).2 d.hp d.hq
        let eU:=fun y:E=>(d.κ*d.p)*((d.sumU (d.ξ i+δ•y)+a.φ (d.ξ i+δ•y))/A-1)-sol.u ‖y‖
        let eV:=fun y:E=>d.p*((d.sumV (d.ξ i+δ•y)+a.ψ (d.ξ i+δ•y))/B-1)-sol.v ‖y‖
        MapsTo (fun y:E=>d.ξ i+δ•y) (ball 0 (2*R)) Ω ∧
        ContDiffOn ℝ 2 eU (ball 0 (2*R)) ∧ ContDiffOn ℝ 2 eV (ball 0 (2*R)) ∧
        ∀y∈closedBall (0:E) R,∀n:ℕ,n ≤ 2→
          ‖iteratedFDeriv ℝ n eU y‖+‖iteratedFDeriv ℝ n eV y‖ ≤
            C*(δ+ε^(m-2)+d.p*ε^η) := by
  obtain ⟨Pb,Cb,hPb,hCb,hbg⟩:=uniform_normalized_background_error_C2_small
    hΩ hb hgraph hJ hk₀ hk (by linarith) hρ hH hCg hCr hinside hsep hR
  obtain ⟨Pm,Cm,hPm,_hCm,hmap⟩:=actual_normalized_background_C2_rate
    hΩ hb hgraph hJ hk₀ hk (by linarith) hρ hH hCg hCr hinside hsep hR
  obtain ⟨Pc,Cc,hPc,hCc,hcorr⟩:=actual_normalized_correction_inner_jets
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hC₀ hR
  refine ⟨Pb+Pm+Pc,Cb+Cc,by positivity,by positivity,?_⟩
  intro d hp a i L δ A B ε sol eU eV
  have hb':=hbg d (by linarith) i
  have hm':=(hmap d (by linarith) i).1
  have hc':=hcorr d (by linarith) a i
  let gU:=fun y:E=>(d.κ*d.p/A)*d.localBackgroundRemainderU i (d.ξ i+δ•y)
  let gV:=fun y:E=>(d.p/B)*d.localBackgroundRemainderV i (d.ξ i+δ•y)
  let cU:=fun y:E=>(d.κ*d.p/A)*closedDatumExtension a.closedPair.1 (d.ξ i+δ•y)
  let cV:=fun y:E=>(d.p/B)*closedDatumExtension a.closedPair.2 (d.ξ i+δ•y)
  have hgU:ContDiffOn ℝ 2 gU (ball 0 (2*R)):=hb'.1
  have hgV:ContDiffOn ℝ 2 gV (ball 0 (2*R)):=hb'.2.1
  have hcU:ContDiffOn ℝ 2 cU (ball 0 (2*R)):=hc'.1.mono (ball_subset_ball (by linarith))
  have hcV:ContDiffOn ℝ 2 cV (ball 0 (2*R)):=hc'.2.1.mono (ball_subset_ball (by linarith))
  have hform:=actual_normalized_background_formulas d i
  have heU:EqOn eU (fun y=>gU y+cU y) (ball 0 (2*R)):=by
    intro y hy
    have hh:=congrFun hform.1 y
    have he:=a.closedPair_eq.1 (subset_closure (hm' hy))
    change closedDatumExtension a.closedPair.1 (d.ξ i+δ•y)=a.φ (d.ξ i+δ•y) at he
    dsimp only [eU,gU,cU]
    rw [he]
    change (d.κ*d.p/A)*d.sumU (d.ξ i+δ•y)-d.κ*d.p=sol.u ‖y‖+gU y at hh
    dsimp only [gU] at hh
    linear_combination hh
  have heV:EqOn eV (fun y=>gV y+cV y) (ball 0 (2*R)):=by
    intro y hy
    have hh:=congrFun hform.2 y
    have he:=a.closedPair_eq.2 (subset_closure (hm' hy))
    change closedDatumExtension a.closedPair.2 (d.ξ i+δ•y)=a.ψ (d.ξ i+δ•y) at he
    dsimp only [eV,gV,cV]
    rw [he]
    change (d.p/B)*d.sumV (d.ξ i+δ•y)-d.p=sol.v ‖y‖+gV y at hh
    dsimp only [gV] at hh
    linear_combination hh
  refine ⟨hm',(hgU.add hcU).congr (fun y hy=>heU hy),
    (hgV.add hcV).congr (fun y hy=>heV hy),?_⟩
  intro y hy n hn
  have hy2:y∈ball (0:E) (2*R):=closedBall_subset_ball (by linarith) hy
  have hyc:y∈closedBall (0:E) (2*R):=closedBall_subset_closedBall (by linarith) hy
  have hn':(n:ℕ∞ω)≤2:=by exact_mod_cast hn
  have hEU:eU =ᶠ[𝓝 y] (fun x=>gU x+cU x):=Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy2) heU
  have hEV:eV =ᶠ[𝓝 y] (fun x=>gV x+cV x):=Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy2) heV
  rw [(hEU.iteratedFDeriv (𝕜:=ℝ) n).self_of_nhds,(hEV.iteratedFDeriv (𝕜:=ℝ) n).self_of_nhds,
    fun_iteratedFDeriv_add_apply ((hgU.contDiffAt (isOpen_ball.mem_nhds hy2)).of_le hn')
      ((hcU.contDiffAt (isOpen_ball.mem_nhds hy2)).of_le hn'),
    fun_iteratedFDeriv_add_apply ((hgV.contDiffAt (isOpen_ball.mem_nhds hy2)).of_le hn')
      ((hcV.contDiffAt (isOpen_ball.mem_nhds hy2)).of_le hn')]
  have hg:=hb'.2.2 y hyc
  have hgb:‖iteratedFDeriv ℝ n gU y‖+‖iteratedFDeriv ℝ n gV y‖≤Cb*(δ+ε^(m-2)):=by
    interval_cases n
    · simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
        (show |gU y|+|gV y|≤Cb*(δ+ε^(m-2)) by linarith [norm_nonneg (fderiv ℝ gU y),norm_nonneg (fderiv ℝ gV y),norm_nonneg (iteratedFDeriv ℝ 2 gU y),norm_nonneg (iteratedFDeriv ℝ 2 gV y)])
    · simp only [norm_iteratedFDeriv_one]
      linarith [abs_nonneg (gU y),abs_nonneg (gV y),norm_nonneg (iteratedFDeriv ℝ 2 gU y),norm_nonneg (iteratedFDeriv ℝ 2 gV y)]
    · linarith [abs_nonneg (gU y),abs_nonneg (gV y),norm_nonneg (fderiv ℝ gU y),norm_nonneg (fderiv ℝ gV y)]
  have hcb:=hc'.2.2 y hy n hn
  change ‖iteratedFDeriv ℝ n cU y‖+‖iteratedFDeriv ℝ n cV y‖≤Cc*d.p*ε^η at hcb
  have hdp:0≤d.p:=le_of_lt (lt_trans zero_lt_one d.hp)
  have hx:0≤δ+ε^(m-2):=by dsimp [δ,ε]; positivity
  have ht:0≤d.p*ε^η:=mul_nonneg hdp (Real.rpow_nonneg (Real.exp_pos _).le _)
  calc
    _≤Cb*(δ+ε^(m-2))+Cc*d.p*ε^η:=by
      linarith [norm_add_le (iteratedFDeriv ℝ n gU y) (iteratedFDeriv ℝ n cU y),
        norm_add_le (iteratedFDeriv ℝ n gV y) (iteratedFDeriv ℝ n cV y)]
    _≤(Cb+Cc)*(δ+ε^(m-2)+d.p*ε^η):=by
      nlinarith only [mul_nonneg hCb.le ht,mul_nonneg hCc.le hx]

end PlanarArxiv.Construction
