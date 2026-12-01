import SharpActualPrescribedSolution
import PaperNonlinearActualSecondBound
import PaperNonlinearClosedBackground
import PaperSharpActualZeroMomentSolution
import PaperSharpActualPrescribedLift
import SharpPrescribedSolutionAlgebra
import SharpWeightedNormAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.SharpInverse
open scoped NNReal
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The continuous-data prescribed-moment clause of the corrected inverse.
The actual compact lift and zero-moment inverse are both constructed, with
one common threshold and both original bounds. The separate fixed-p
Holder-space isomorphism is not asserted by this theorem. -/
theorem actual_sharp_prescribed_moment_solution {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l t ρ H Cg Cr σ η M:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l t) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η < m-2) (hM:0 < M)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hone:∀s,0 ≤ s→s ≤ ρ→χ s=1)
    (hcut:∀s,3*ρ ≤ s→χ s=0) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      ‖z‖ ≤ M*(Real.exp (-(d.p*concentrationRate d.κ)))^η→
      ∀f g:E→ℝ,ContinuousOn f (closure Ω) → ContinuousOn g (closure Ω) →
      ∀r:Fin N×Fin 2→ℝ,∃u v:E→ℝ,∃c:Fin N×Fin 2→ℝ,
        d.SharpSolution z χ f g u v c r ∧
        DeGiorgi.MemH01 u Ω ∧ DeGiorgi.MemH01 v Ω ∧
        ContDiffOn ℝ 1 u (closure Ω) ∧ ContDiffOn ℝ 1 v (closure Ω) ∧
        EqOn u (fun _=>0) (frontier Ω) ∧ EqOn v (fun _=>0) (frontier Ω) ∧
        (∀s:ℝ,1 < s→
          DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp 2 (ENNReal.ofReal s) u Ω ∧
          DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp 2 (ENNReal.ofReal s) v Ω) ∧
        starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v ≤
          C*d.p*(d.forcingSize σ f g+∑j,|r j|) ∧
        (∑j,|c j|) ≤ C*(d.forcingSize σ f g+∑j,|r j|) ∧
        ∀u' v' c',d.SharpSolution z χ f g u' v' c' r→
          EqOn u' u (closure Ω) ∧ EqOn v' v (closure Ω) ∧ c'=c := by
  obtain ⟨P₀,A,hP₀,hA,hZero⟩:=actual_sharp_zero_moment_solution hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk
    hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hM hχb hχ hnear hcut
  obtain ⟨P₁,B,hP₁,hB,hLift⟩:=actual_prescribed_lift_uniform hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk
    (by linarith) hσ.le hm.le hρ hH hCg hCr hη hM hK hinside hsep hχ.continuous hone hcut
  let C:=A*(B+1)+2*B+1
  have hC:0 < C:=by dsimp [C]; positivity
  refine ⟨max P₀ P₁,C,hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro d hd z hz f g hf hg r
  let vL:=finiteLift (actualMomentLift d) r
  let Fu:=fun x=>-Laplacian.laplacian vL x-d.sharpPotentialU z x*vL x
  let Fv:=fun x=>-Laplacian.laplacian vL x-d.sharpPotentialV z x*vL x
  let w:=residualWeight σ
    (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ
  let R:ℝ:=∑j,|r j|
  let W:ℝ:=d.forcingSize σ f g
  have hR:0 ≤ R:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have hw:∀x∈Ω,1 ≤ w x:=fun x _=>(residualWeight_bounds σ _ d.ξ (fun _=>Real.exp_pos _) x).1
  have hW:0 ≤ W:=add_nonneg (continuous_datum_starGauge hb hf hw).2.1
    (continuous_datum_starGauge hb hg hw).2.1
  have hQ:∀i,ContinuousOn (d.testingWeight χ i) (closure Ω):=fun i=>
    (translationTestingWeight_continuous hχ.continuous _ _ _).continuousOn
  obtain ⟨hVC,_hComp,_hSupport,hFu,hFv,hLSol,hLSup,hLWeight⟩:=
    hLift d ((le_max_right _ _).trans hd) z hz r
  change d.SharpSolution z χ Fu Fv vL vL 0 r at hLSol
  change ∀x:E,|vL x|+|vL x| ≤ B*R at hLSup
  obtain ⟨u₀,v₀,c,hs,hH1,hH2,hUC,hVC₀,hUB,hVB,hW2,hSup,hCoeff,hUnique⟩:=
    hZero d ((le_max_left _ _).trans hd) z hz (f-Fu) (g-Fv) (hf.sub hFu) (hg.sub hFv)
  have hsol:d.SharpSolution z χ f g (u₀+vL) (v₀+vL) c r:=by
    simpa only [sub_add_cancel,add_zero,zero_add] using hs.add hΩ hb hQ hLSol
  rcases d.sharpSolution_regularity z (hχ.of_le (by norm_num)) hnear hf hg hsol with
    ⟨huH,hvH,huC,hvC,huB,hvB,hReg⟩
  have hForced:d.forcingSize σ (f-Fu) (g-Fv) ≤ (B+1)*(W+R):=by
    have htri:=pairStarGauge_sub_le hb hw hf hg hFu hFv
    have hplus:W+B*R ≤ (B+1)*(W+R):=by nlinarith [mul_nonneg hB.le hW]
    apply le_trans _ hplus
    change starGauge Ω w (f-Fu)+starGauge Ω w (g-Fv) ≤ _
    change starGauge Ω w Fu+starGauge Ω w Fv ≤ B*R at hLWeight
    change starGauge Ω w (fun x=>f x-Fu x)+starGauge Ω w (fun x=>g x-Fv x) ≤
      W+(starGauge Ω w Fu+starGauge Ω w Fv) at htri
    exact htri.trans (add_le_add le_rfl hLWeight)
  have hp:1 ≤ d.p:=d.hp.le
  have hp0:0 ≤ d.p:=by linarith
  have hWR:0 ≤ W+R:=add_nonneg hW hR
  have hLS:starGauge Ω (fun _=>1) vL+starGauge Ω (fun _=>1) vL ≤ 2*B*R:=by
    have hh:=(paired_starGauge_bound (Ω:=Ω) (w:=fun _:E=>(1:ℝ)) (f:=vL) (g:=vL)
      (show 0 ≤ B*R by positivity) (fun _ _=>by norm_num)
      (fun x _=>by simpa only [div_one] using hLSup x)).2.2
    nlinarith only [hh]
  refine ⟨u₀+vL,v₀+vL,c,hsol,huH,hvH,huC,hvC,huB,hvB,hReg,?_,?_,?_⟩
  · have htri:=pairStarGauge_add_le hb (w:=fun _:E=>(1:ℝ)) (fun _ _=>le_rfl)
      hUC.continuousOn hVC₀.continuousOn hVC.continuous.continuousOn hVC.continuous.continuousOn
    have hSup':starGauge Ω (fun _=>1) u₀+starGauge Ω (fun _=>1) v₀ ≤
        A*d.p*((B+1)*(W+R)):=hSup.trans
      (mul_le_mul_of_nonneg_left hForced (mul_nonneg hA.le hp0))
    have hRbound:2*B*R ≤ 2*B*d.p*(W+R):=by
      have h1:R ≤ d.p*(W+R):=by nlinarith [mul_nonneg (show 0 ≤ d.p-1 by linarith) hWR]
      nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*B by positivity)]
    change _ ≤ C*d.p*(W+R)
    dsimp only [C]
    change starGauge Ω (fun _=>1) (u₀+vL)+starGauge Ω (fun _=>1) (v₀+vL) ≤ _ at htri
    nlinarith only [htri,hSup',hLS,hRbound,mul_nonneg hp0 hWR]
  · have hc:=hCoeff.trans (mul_le_mul_of_nonneg_left hForced hA.le)
    change _ ≤ C*(W+R)
    dsimp only [C]
    nlinarith [mul_nonneg hB.le hWR]
  · intro u' v' c' hs'
    have hsub:d.SharpSolution z χ (f-Fu) (g-Fv) (u'-vL) (v'-vL) c' 0:=by
      simpa only [sub_zero,sub_self] using hs'.sub hΩ hb hQ hLSol
    obtain ⟨h1,h2,hc⟩:=hUnique (u'-vL) (v'-vL) c' hsub
    refine ⟨?_,?_,hc⟩
    · intro x hx
      have he:=h1 hx
      change u' x=(u₀ x+vL x)
      change u' x-vL x=u₀ x at he
      linarith
    · intro x hx
      have he:=h2 hx
      change v' x=(v₀ x+vL x)
      change v' x-vL x=v₀ x at he
      linarith

end PlanarArxiv.Construction
