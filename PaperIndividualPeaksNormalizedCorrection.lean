import IndividualPeaksNormalizedCorrection
import PaperCorrectionClosedPair
import PaperNonlinearActualInnerOrdinaryJets
import PaperNonlinearActualAnnularGradient
import PaperReducedActualCorrectionGramDecay

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open RadialPower.IndividualPeaks
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_normalized_correction_inner_jets {N:ℕ} {Ω:Set E}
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
        let v:=fun y:E=>(d.κ*d.p/A)*closedDatumExtension a.closedPair.1 (d.ξ i+δ•y)
        let w:=fun y:E=>(d.p/B)*closedDatumExtension a.closedPair.2 (d.ξ i+δ•y)
        ContDiffOn ℝ 2 v (ball 0 (3*R)) ∧ ContDiffOn ℝ 2 w (ball 0 (3*R)) ∧
        ∀y∈closedBall (0:E) R,∀n:ℕ,n ≤ 2→
          ‖iteratedFDeriv ℝ n v y‖+‖iteratedFDeriv ℝ n w y‖ ≤ C*d.p*(Real.exp (-(d.p*concentrationRate d.κ)))^η := by
  obtain ⟨Pi,Ci,hPi,hCi,hInner⟩:=actual_nonlinear_inner_ordinary_jets
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hC₀ hC₀.le hR
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
  let b₀:=Real.exp (-(2*H+2/k₀+2*k₁+1))
  have hb₀:0<b₀:=Real.exp_pos _
  let lam0:=k₀/(2*(1+k₁))
  have hlam:0<lam0:=(concentrationRate_compact_bounds hk₀ (show k₀∈Icc k₀ k₁ from ⟨le_rfl,hk⟩)).1
  let D:=(k₁+1)/b₀
  have hk₁:0<k₁:=hk₀.trans_le hk
  have hD:0<D:=by dsimp [D]; positivity
  refine ⟨Pi+2+2/k₀,D*Ci,by positivity,by positivity,?_⟩
  intro d hp a i L δ A B v w
  have hp0:0<d.p:=by linarith [div_pos (by norm_num : (0:ℝ)<2) hk₀]
  have hp2:2≤d.p:=by linarith [div_pos (by norm_num : (0:ℝ)<2) hk₀]
  have hq2:2≤d.κ*d.p:=by
    have hcut:2/k₀≤d.p:=by linarith
    have hh:2≤d.p*k₀:=(div_le_iff₀ hk₀).mp hcut
    nlinarith [mul_le_mul_of_nonneg_right d.hκ.1 hp0.le]
  have hq0:0<d.κ*d.p:=by linarith
  have hlow: b₀≤A ∧ b₀≤B:=by
    have hh:=(uniform_compact_amplitude_lower k₀ k₁ H hk₀ hk hH).2 d.p d.κ
      (concentrationRate d.κ) (d.z i).1 hp2 hq2 d.hκ
      (hlam.le.trans (concentrationRate_compact_bounds hk₀ d.hκ).2.1) (d.hz i).1
    simpa only [b₀,A,B,L] using hh
  have hcoefU:d.κ*d.p/A≤D*d.p:=calc
    _≤d.κ*d.p/b₀:=div_le_div_of_nonneg_left hq0.le hb₀ hlow.1
    _≤(k₁+1)*d.p/b₀:=div_le_div_of_nonneg_right (by nlinarith [d.hκ.2]) hb₀.le
    _=D*d.p:=by dsimp [D]; ring
  have hcoefV:d.p/B≤D*d.p:=calc
    _≤d.p/b₀:=div_le_div_of_nonneg_left hp0.le hb₀ hlow.2
    _≤(k₁+1)*d.p/b₀:=div_le_div_of_nonneg_right (by nlinarith) hb₀.le
    _=D*d.p:=by dsimp [D]; ring
  have hi:=hInner d (by linarith [div_pos (by norm_num : (0:ℝ)<2) hk₀])
    a.closedPair a.c a.closedPair_solution a.closedPair_norm a.multiplierSmall i
  let v₀:=fun y:E=>closedDatumExtension a.closedPair.1 (d.ξ i+δ•y)
  let w₀:=fun y:E=>closedDatumExtension a.closedPair.2 (d.ξ i+δ•y)
  have hv₀:ContDiffOn ℝ 2 v₀ (ball 0 (3*R)):=hi.1
  have hw₀:ContDiffOn ℝ 2 w₀ (ball 0 (3*R)):=hi.2.1
  refine ⟨contDiffOn_const.mul hv₀,contDiffOn_const.mul hw₀,?_⟩
  intro y hy n hn
  have hy3:y∈ball (0:E) (3*R):=by
    have hh:dist y 0≤R:=hy
    change dist y 0<3*R
    linarith
  have hn':(n:ℕ∞ω)≤2:=by exact_mod_cast hn
  have hjU:=iteratedFDeriv_const_smul_apply' (𝕜:=ℝ) (a:=d.κ*d.p/A) (x:=y)
    ((hv₀.contDiffAt (isOpen_ball.mem_nhds hy3)).of_le hn')
  have hjV:=iteratedFDeriv_const_smul_apply' (𝕜:=ℝ) (a:=d.p/B) (x:=y)
    ((hw₀.contDiffAt (isOpen_ball.mem_nhds hy3)).of_le hn')
  have hnu:‖iteratedFDeriv ℝ n v y‖=(d.κ*d.p/A)*‖iteratedFDeriv ℝ n v₀ y‖:=by
    simpa only [smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hq0 (hb₀.trans_le hlow.1))] using congrArg norm hjU
  have hnv:‖iteratedFDeriv ℝ n w y‖=(d.p/B)*‖iteratedFDeriv ℝ n w₀ y‖:=by
    simpa only [smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hp0 (hb₀.trans_le hlow.2))] using congrArg norm hjV
  have hij:=hi.2.2.1 y hy n hn
  change ‖iteratedFDeriv ℝ n v₀ y‖+‖iteratedFDeriv ℝ n w₀ y‖≤Ci*(Real.exp (-(d.p*concentrationRate d.κ)))^η at hij
  rw [hnu,hnv]
  calc
    _≤(D*d.p)*(‖iteratedFDeriv ℝ n v₀ y‖+‖iteratedFDeriv ℝ n w₀ y‖):=by
      nlinarith only [mul_le_mul_of_nonneg_right hcoefU (norm_nonneg (iteratedFDeriv ℝ n v₀ y)),
        mul_le_mul_of_nonneg_right hcoefV (norm_nonneg (iteratedFDeriv ℝ n w₀ y))]
    _≤(D*d.p)*(Ci*(Real.exp (-(d.p*concentrationRate d.κ)))^η):=mul_le_mul_of_nonneg_left hij (by positivity)
    _=D*Ci*d.p*(Real.exp (-(d.p*concentrationRate d.κ)))^η:=by ring

end PlanarArxiv.Construction
