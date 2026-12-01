import PaperNonlinearFamilySpatialCore
import PaperNonlinearActualInnerOrdinaryJets
import PaperNonlinearActualAnnularGradient
import PaperReducedActualCorrectionGramDecay

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_family_normalized_correction_C2_rate {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg σ η M Cc R:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone:∀s,0 ≤ s→s ≤ ρ→χ s=1) (hcut:∀s,3*ρ ≤ s→χ s=0)
    (hM:0 < M) (hCc:0 ≤ Cc) (hR:0 < R) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧ ∀p:ℝ,P ≤ p→
      ∀a:ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,
      ∀t:Icc k₀ k₁ × K,∀i:Fin N,
        let L:=(a.d t).p*concentrationRate (a.d t).κ+((a.d t).z i).1
        let δ:=Real.exp (-L)
        let A:=amplitudeU p ((t.1:ℝ)*p) L
        let B:=amplitudeV p ((t.1:ℝ)*p) L
        let v:=fun y:E=>((t.1:ℝ)*p/A)*closedDatumExtension (a.z t).1 ((a.d t).ξ i+δ•y)
        let w:=fun y:E=>(p/B)*closedDatumExtension (a.z t).2 ((a.d t).ξ i+δ•y)
        ContDiffOn ℝ 2 v (ball 0 (3*R)) ∧ ContDiffOn ℝ 2 w (ball 0 (3*R)) ∧
        ∀y∈closedBall (0:E) R,∀n:ℕ,n ≤ 2→
          ‖iteratedFDeriv ℝ n v y‖+‖iteratedFDeriv ℝ n w y‖ ≤ C/p := by
  obtain ⟨Pi,Ci,Ca,hPi,hCi,_hCa,hInner⟩:=actual_family_inner_annular_uniform
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hM hCc hR
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
  let b₀:=Real.exp (-(2*H+2/k₀+2*k₁+1))
  have hb₀:0<b₀:=Real.exp_pos _
  let lam0:=k₀/(2*(1+k₁))
  have hlam:0<lam0:=(concentrationRate_compact_bounds hk₀ (show k₀∈Icc k₀ k₁ from ⟨le_rfl,hk⟩)).1
  let D:=(k₁+1)/b₀
  let F:=(1/(lam0*(η/2)))^2
  have hk₁:0<k₁:=hk₀.trans_le hk
  have hD:0<D:=by dsimp [D]; positivity
  have hF:0<F:=by dsimp [F]; positivity
  refine ⟨Pi+2+2/k₀,D*Ci*F,by positivity,by positivity,?_⟩
  intro p hp a t i L δ A B v w
  have hp0:0<p:=by linarith [div_pos (by norm_num : (0:ℝ)<2) hk₀]
  have hp2:2≤p:=by linarith [div_pos (by norm_num : (0:ℝ)<2) hk₀]
  have hq2:2≤(t.1:ℝ)*p:=by
    have hcut:2/k₀≤p:=by linarith
    have hh:2≤p*k₀:=(div_le_iff₀ hk₀).mp hcut
    nlinarith [mul_le_mul_of_nonneg_right t.1.property.1 hp0.le]
  have hq0:0<(t.1:ℝ)*p:=by linarith
  have hlow: b₀≤A ∧ b₀≤B:=by
    have hh:=(uniform_compact_amplitude_lower k₀ k₁ H hk₀ hk hH).2 p t.1
      (concentrationRate t.1) ((a.d t).z i).1 hp2 hq2 t.1.property
      (hlam.le.trans (concentrationRate_compact_bounds hk₀ t.1.property).2.1) ((a.d t).hz i).1
    simpa only [b₀,A,B,L,a.hdp,a.hdk] using hh
  have hcoefU:(t.1:ℝ)*p/A≤D*p:=calc
    _≤(t.1:ℝ)*p/b₀:=div_le_div_of_nonneg_left hq0.le hb₀ hlow.1
    _≤(k₁+1)*p/b₀:=div_le_div_of_nonneg_right (by nlinarith [t.1.property.2]) hb₀.le
    _=D*p:=by dsimp [D]; ring
  have hcoefV:p/B≤D*p:=calc
    _≤p/b₀:=div_le_div_of_nonneg_left hp0.le hb₀ hlow.2
    _≤(k₁+1)*p/b₀:=div_le_div_of_nonneg_right (by nlinarith) hb₀.le
    _=D*p:=by dsimp [D]; ring
  have hi:=(hInner p (by linarith [div_pos (by norm_num : (0:ℝ)<2) hk₀]) a).1 t i
  let v₀:=fun y:E=>closedDatumExtension (a.z t).1 ((a.d t).ξ i+δ•y)
  let w₀:=fun y:E=>closedDatumExtension (a.z t).2 ((a.d t).ξ i+δ•y)
  have hv₀:ContDiffOn ℝ 2 v₀ (ball 0 (3*R)):=hi.1
  have hw₀:ContDiffOn ℝ 2 w₀ (ball 0 (3*R)):=hi.2.1
  refine ⟨contDiffOn_const.mul hv₀,contDiffOn_const.mul hw₀,?_⟩
  intro y hy n hn
  have hy3:y∈ball (0:E) (3*R):=by
    have hh:dist y 0≤R:=hy
    change dist y 0<3*R
    linarith
  have hn':(n:ℕ∞ω)≤2:=by exact_mod_cast hn
  have hjU:=iteratedFDeriv_const_smul_apply' (𝕜:=ℝ) (a:=(t.1:ℝ)*p/A) (x:=y)
    ((hv₀.contDiffAt (isOpen_ball.mem_nhds hy3)).of_le hn')
  have hjV:=iteratedFDeriv_const_smul_apply' (𝕜:=ℝ) (a:=p/B) (x:=y)
    ((hw₀.contDiffAt (isOpen_ball.mem_nhds hy3)).of_le hn')
  have hnu:‖iteratedFDeriv ℝ n v y‖=((t.1:ℝ)*p/A)*‖iteratedFDeriv ℝ n v₀ y‖:=by
    simpa only [smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hq0 (hb₀.trans_le hlow.1))] using congrArg norm hjU
  have hnv:‖iteratedFDeriv ℝ n w y‖=(p/B)*‖iteratedFDeriv ℝ n w₀ y‖:=by
    simpa only [smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hp0 (hb₀.trans_le hlow.2))] using congrArg norm hjV
  have hij:=hi.2.2.1 y hy n hn
  change ‖iteratedFDeriv ℝ n v₀ y‖+‖iteratedFDeriv ℝ n w₀ y‖≤Ci*(Real.exp (-(p*concentrationRate t.1)))^η at hij
  have he:=scaled_exponential_power_reciprocal hp0 hlam (concentrationRate_compact_bounds hk₀ t.1.property).2.1 hη
  change p*(Real.exp (-(p*concentrationRate t.1)))^η≤F/p at he
  rw [hnu,hnv]
  calc
    _≤(D*p)*(‖iteratedFDeriv ℝ n v₀ y‖+‖iteratedFDeriv ℝ n w₀ y‖):=by
      nlinarith only [mul_le_mul_of_nonneg_right hcoefU (norm_nonneg (iteratedFDeriv ℝ n v₀ y)),
        mul_le_mul_of_nonneg_right hcoefV (norm_nonneg (iteratedFDeriv ℝ n w₀ y))]
    _≤(D*p)*(Ci*(Real.exp (-(p*concentrationRate t.1)))^η):=mul_le_mul_of_nonneg_left hij (by positivity)
    _=(D*Ci)*(p*(Real.exp (-(p*concentrationRate t.1)))^η):=by ring
    _≤(D*Ci)*(F/p):=mul_le_mul_of_nonneg_left he (by positivity)
    _=D*Ci*F/p:=by ring

end PlanarArxiv.Construction
