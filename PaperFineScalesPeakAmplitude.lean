import FineScalesPeakAmplitude
import PaperIndividualPeaksSharpInnerError
import FineScalesPeakSandwich

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open RadialPower.IndividualPeaks RadialPower.FineScales
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric RadialShooting
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open IndividualPeaks ReducedEquations NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_peak_heights_match_amplitudes {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀:0 < α₀) (hα₀1:α₀ < 1)
    {k₀ k₁ m l u ρ H Cg Cr σ η C₀ R:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N → E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ → ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone:∀s,0 ≤ s → s ≤ ρ → χ s=1) (hcut:∀s,3*ρ ≤ s → χ s=0)
    (hC₀:0 < C₀) (hR:0 < R) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p → 
      ∀a:ActualNonlinearCorrection d χ η C₀,∀i:Fin N,
        let L:=d.p*concentrationRate d.κ+(d.z i).1
        let δ:=Real.exp (-L)
        let A:=amplitudeU d.p (d.κ*d.p) L
        let B:=amplitudeV d.p (d.κ*d.p) L
        let ε:=Real.exp (-(d.p*concentrationRate d.κ))
        let s:=massRatioParameter globalSolution d.κ+(d.z i).2/d.p
        let f:=fun y:E=>(d.κ*d.p)*((d.sumU (d.ξ i+δ•y)+a.φ (d.ξ i+δ•y))/A-1)
        let g:=fun y:E=>d.p*((d.sumV (d.ξ i+δ•y)+a.ψ (d.ξ i+δ•y))/B-1)
        ∀yU yV:E,yU∈closedBall 0 R  → yV∈closedBall 0 R  → f 0 ≤ f yU  → g 0 ≤ g yV  → 
          |d.sumU (d.ξ i+δ•yU)+a.φ (d.ξ i+δ•yU)-A*(1+s/(d.κ*d.p))|+
          |d.sumV (d.ξ i+δ•yV)+a.ψ (d.ξ i+δ•yV)-B| ≤ C*ε^η := by
  obtain ⟨Pe,Ce,hPe,hCe,herr⟩:=actual_total_finite_profile_sharp_inner_error
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hC₀ hR
  obtain ⟨Pa,Da,Ca,hPa,_hDa,hCa,hamp⟩:=actual_amplitudes_uniform_prefactors hk₀ hk
    (show (0:ℝ) ≤ 1 by norm_num) hH
  refine ⟨max Pe Pa,2*Ca*Ce,lt_of_lt_of_le hPe (le_max_left _ _),by positivity,?_⟩
  intro d hp a i L δ A B ε s f g yU yV hyU hyV hmaxU hmaxV
  have hp0:0 < d.p:=lt_trans zero_lt_one d.hp
  have hq0:0 < d.κ*d.p:=lt_trans zero_lt_one d.hq
  have hlam:concentrationRate d.κ ≤ 1:=by
    have hkpos:=hk₀.trans_le d.hκ.1
    unfold concentrationRate
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have ha:=hamp d.p d.κ (concentrationRate d.κ) (d.z i).1
    ((le_max_right _ _).trans hp) d.hκ hlam (d.hz i).1
  have he:=herr d ((le_max_left _ _).trans hp) a i
  let sol:=matchedProfile d.p d.κ (d.z i).2 d.hp d.hq
  have heval:∀y∈closedBall (0:E) R,
      |f y-sol.u ‖y‖|+|g y-sol.v ‖y‖| ≤ Ce*d.p*ε^η:=by
    intro y hy
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using he.2.2.2 y hy 0 (by norm_num)
  have he0:=heval 0 (mem_closedBall_self hR.le)
  have heU:=heval yU hyU
  have heV:=heval yV hyV
  have hs0:sol.u 0=s:=sol.initial_u
  have hv0:sol.v 0=0:=sol.initial_v
  simp only [norm_zero,hs0,hv0,sub_zero] at he0
  have hboundU:=peak_height_sandwich ha.2.2.1 hq0
    (sol.central_bounds ‖yU‖ (norm_nonneg _)).1 hmaxU
    (show |f 0-s| ≤ Ce*d.p*ε^η by linarith [abs_nonneg (g 0)])
    (show |f yU-sol.u ‖yU‖| ≤ Ce*d.p*ε^η by linarith [abs_nonneg (g yU-sol.v ‖yU‖)])
  have hboundV:=peak_height_sandwich ha.2.2.2.1 hp0
    (sol.central_bounds ‖yV‖ (norm_nonneg _)).2 hmaxV
    (show |g 0-0| ≤ Ce*d.p*ε^η by rw [sub_zero]; linarith [abs_nonneg (f 0-s)])
    (show |g yV-sol.v ‖yV‖| ≤ Ce*d.p*ε^η by linarith [abs_nonneg (f yV-sol.u ‖yV‖)])
  simp only [zero_div,add_zero,mul_one] at hboundV
  have hAU:A/(d.κ*d.p) ≤ Ca/d.p:=ha.2.2.2.2.2.2.1
  have hBV:B/d.p ≤ Ca/d.p:=ha.2.2.2.2.2.2.2
  have hnonneg:0 ≤ Ce*d.p*ε^η:=by positivity
  calc
    _ ≤ (A/(d.κ*d.p))*(Ce*d.p*ε^η)+(B/d.p)*(Ce*d.p*ε^η):=add_le_add hboundU hboundV
    _ ≤ (Ca/d.p)*(Ce*d.p*ε^η)+(Ca/d.p)*(Ce*d.p*ε^η):=
      add_le_add (mul_le_mul_of_nonneg_right hAU hnonneg) (mul_le_mul_of_nonneg_right hBV hnonneg)
    _ = (2*Ca*Ce)*ε^η:=by field_simp; ring

end PlanarArxiv.Construction
