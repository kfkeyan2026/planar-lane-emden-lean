import FineScalesActualHeights
import PaperFineScalesPeakAmplitude
import FineScalesAmplitudeExpansion
import PaperFineScalesMatchingRemainders
import FineScalesHeightAlgebra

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
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem actual_peak_heights_fine_expansion {N:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀:0 < α₀) (hα₀1:α₀ < 1)
    {k₀ k₁ m l u ρ H Cg Cr σ η C₀:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N → Plane)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ → ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone:∀s,0 ≤ s → s ≤ ρ → χ s=1) (hcut:∀s,3*ρ ≤ s → χ s=0)
    (hC₀:0 < C₀) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      ‖d.z-leadingConfiguration d.κ (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) d.ξ‖ ≤ 1→
      ∀a:ActualNonlinearCorrection d χ η C₀,∀i:Fin N,
        let L:=d.p*concentrationRate d.κ+(d.z i).1
        let δ:=Real.exp (-L)
        let ellstar:=2*Real.pi*configurationPhi (canonicalRobin hΩ hb hgraph)
          (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) d.ξ i+radialLambda d.κ
        let s₀:=massRatioParameter globalSolution d.κ
        let U:=fun x:Plane=>d.sumU x+a.φ x
        let V:=fun x:Plane=>d.sumV x+a.ψ x
        ∀xU xV:Plane,‖xU-d.ξ i‖ ≤ δ→‖xV-d.ξ i‖ ≤ δ→
        U (d.ξ i) ≤ U xU→V (d.ξ i) ≤ V xV→
        |U xU/Real.exp (1/(1+d.κ))-
          (1+(-Real.log d.p+2*concentrationRate d.κ+2*ellstar+s₀)/(d.κ*d.p))|+
        |V xV/Real.exp (d.κ/(1+d.κ))-
          (1+(-Real.log d.p-Real.log d.κ+2*concentrationRate d.κ/d.κ+2*ellstar)/d.p)|
          ≤ C*(Real.log d.p)^2/d.p^2 := by
  obtain ⟨Pm,Cm,hPm,hCm,hmatch⟩:=actual_background_scale_shape hΩ hb hgraph hk₀ hk hK hsub
  obtain ⟨Pp,Cp,hPp,hCp,hpeak⟩:=actual_peak_heights_match_amplitudes
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hC₀ (by norm_num : (0:ℝ)<1)
  obtain ⟨Pa,Ca,hPa,hCa,hamp⟩:=actual_amplitude_first_order hk₀ hk hH
  obtain ⟨Pd,Da,hPd,hDa,hcoarse⟩:=actual_amplitudes_uniform_log_rate hk₀ hk hH
  let lam0:=k₀/(2*(1+k₁))
  have hlam:0 < lam0:=(concentrationRate_compact_bounds hk₀
    (show k₀∈Icc k₀ k₁ from ⟨le_rfl,hk⟩)).1
  let T:=(1/(lam0*(η/2)))^2
  have hT:0 < T:=by dsimp [T]; positivity
  let S:=|l|+|u|+H
  have hS:0 ≤ S:=by dsimp [S]; positivity
  let E₀:=Real.exp 1
  have hE:0 < E₀:=Real.exp_pos _
  let D:=Cp*T+Ca+2*E₀*Cm/k₀+2*E₀*Cm+Da*S/k₀+E₀*H/k₀
  have hD:0 < D:=by dsimp [D]; positivity
  refine ⟨Pm+Pp+Pa+Pd+Real.exp 1,4*D,by positivity,by positivity,?_⟩
  intro d hp htube a i L δ ellstar s₀ U V xU xV hxU hxV hcU hcV
  have hpM:Pm ≤ d.p:=by linarith [Real.exp_pos (1:ℝ)]
  have hpP:Pp ≤ d.p:=by linarith [Real.exp_pos (1:ℝ)]
  have hpA:Pa ≤ d.p:=by linarith [Real.exp_pos (1:ℝ)]
  have hpD:Pd ≤ d.p:=by linarith [Real.exp_pos (1:ℝ)]
  have hpE:Real.exp 1 ≤ d.p:=by linarith
  have hp0:0 < d.p:=zero_lt_one.trans d.hp
  have hq0:0 < d.κ*d.p:=zero_lt_one.trans d.hq
  have hκ0:0 < d.κ:=hk₀.trans_le d.hκ.1
  have hlog:1 ≤ Real.log d.p:=by
    have hh:=Real.log_le_log (Real.exp_pos (1:ℝ)) hpE
    simpa only [Real.log_exp] using hh
  let W:=1+Real.log d.p
  have hW:1 ≤ W:=by dsimp [W]; linarith
  have hW2:1 ≤ W^2:=by nlinarith
  let ε:=Real.exp (-(d.p*concentrationRate d.κ))
  let A:=amplitudeU d.p (d.κ*d.p) L
  let B:=amplitudeV d.p (d.κ*d.p) L
  let A₀:=Real.exp (1/(1+d.κ))
  let B₀:=Real.exp (d.κ/(1+d.κ))
  let s:=s₀+(d.z i).2/d.p
  let bU:=(-Real.log d.p+2*concentrationRate d.κ+2*(d.z i).1)/(d.κ*d.p)
  let bV:=(-Real.log d.p-Real.log d.κ+2*concentrationRate d.κ/d.κ+2*(d.z i).1)/d.p
  let bU₀:=(-Real.log d.p+2*concentrationRate d.κ+2*ellstar)/(d.κ*d.p)
  let bV₀:=(-Real.log d.p-Real.log d.κ+2*concentrationRate d.κ/d.κ+2*ellstar)/d.p
  have hδ:0 < δ:=Real.exp_pos _
  have hA:0 < A:=Real.exp_pos _
  have hB:0 < B:=Real.exp_pos _
  let yU:=δ⁻¹ • (xU-d.ξ i)
  let yV:=δ⁻¹ • (xV-d.ξ i)
  have hxyU:d.ξ i+δ • yU=xU:=by simp only [yU,smul_smul,mul_inv_cancel₀ hδ.ne',one_smul]; abel
  have hxyV:d.ξ i+δ • yV=xV:=by simp only [yV,smul_smul,mul_inv_cancel₀ hδ.ne',one_smul]; abel
  have hyU:yU∈closedBall (0:Plane) 1:=by
    rw [mem_closedBall,dist_zero_right]
    simpa only [yU,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hδ,inv_mul_eq_div] using
      (div_le_one hδ).mpr hxU
  have hyV:yV∈closedBall (0:Plane) 1:=by
    rw [mem_closedBall,dist_zero_right]
    simpa only [yV,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hδ,inv_mul_eq_div] using
      (div_le_one hδ).mpr hxV
  have hcenterU:(d.κ*d.p)*(U (d.ξ i+δ • (0:Plane))/A-1) ≤
      (d.κ*d.p)*(U (d.ξ i+δ • yU)/A-1):=by
    simp only [smul_zero,add_zero,hxyU]
    gcongr
  have hcenterV:d.p*(V (d.ξ i+δ • (0:Plane))/B-1) ≤
      d.p*(V (d.ξ i+δ • yV)/B-1):=by
    simp only [smul_zero,add_zero,hxyV]
    gcongr
  have hpk:=hpeak d hpP a i yU yV hyU hyV hcenterU hcenterV
  change |U (d.ξ i+δ • yU)-A*(1+s/(d.κ*d.p))|+|V (d.ξ i+δ • yV)-B| ≤ Cp*ε^η at hpk
  rw [hxyU,hxyV] at hpk
  have hrp:=scaled_exponential_power_reciprocal hp0 hlam
    (concentrationRate_compact_bounds hk₀ d.hκ).2.1 hη
  change d.p*ε^η ≤ T/d.p at hrp
  have heps:ε^η ≤ T/d.p^2:=by
    calc
      ε^η=(d.p*ε^η)/d.p:=by field_simp
      _ ≤ (T/d.p)/d.p:=div_le_div_of_nonneg_right hrp hp0.le
      _=T/d.p^2:=by ring
  have hpk':|U xU-A*(1+s/(d.κ*d.p))|+|V xV-B| ≤ (Cp*T)*W^2/d.p^2:=by
    calc
      _ ≤ Cp*ε^η:=hpk
      _ ≤ Cp*(T/d.p^2):=mul_le_mul_of_nonneg_left heps hCp.le
      _=(Cp*T)/d.p^2:=by ring
      _ ≤ (Cp*T)*W^2/d.p^2:=div_le_div_of_nonneg_right (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hW2 (mul_pos hCp hT).le) (sq_nonneg d.p)
  have hAmp:= (hamp d.p d.κ (d.z i).1 hpA d.hκ (d.hz i).1).2.2
  have hCo:= (hcoarse d.p d.κ (d.z i).1 hpD d.hκ (d.hz i).1).2.2
  have hCoU:|A-A₀| ≤ Da*W/d.p:=by linarith [abs_nonneg (B-B₀)]
  have hmat:|(d.z i).1-ellstar| ≤ Cm/d.p:=(hmatch ρ H Cg Cr m d hpM htube i).1
  have hbu:|bU-bU₀| ≤ 2*Cm/(k₀*d.p^2):=by
    have he:bU-bU₀=2*((d.z i).1-ellstar)/(d.κ*d.p):=by dsimp [bU,bU₀]; ring
    rw [he,abs_div,abs_mul,abs_of_pos hq0,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ 2*(Cm/d.p)/(d.κ*d.p):=by gcongr
      _ ≤ 2*(Cm/d.p)/(k₀*d.p):=div_le_div_of_nonneg_left (by positivity) (mul_pos hk₀ hp0)
        (mul_le_mul_of_nonneg_right d.hκ.1 hp0.le)
      _=2*Cm/(k₀*d.p^2):=by ring
  have hbv:|bV-bV₀| ≤ 2*Cm/d.p^2:=by
    have he:bV-bV₀=2*((d.z i).1-ellstar)/d.p:=by dsimp [bV,bV₀]; ring
    rw [he,abs_div,abs_mul,abs_of_pos hp0,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ 2*(Cm/d.p)/d.p:=by gcongr
      _=2*Cm/d.p^2:=by ring
  have hsdiff:|s-s₀| ≤ H/d.p:=by
    dsimp only [s]
    rw [add_sub_cancel_left,abs_div,abs_of_pos hp0]
    exact div_le_div_of_nonneg_right (d.hz i).2 hp0.le
  have hs₀:|s₀| ≤ |l|+|u|:=by
    have hh:=hJ.contains d.κ d.hκ
    change l < s₀ ∧ s₀ < u at hh
    exact abs_le.mpr ⟨by linarith [hh.1,neg_abs_le l,abs_nonneg u],by linarith [hh.2,le_abs_self u,abs_nonneg l]⟩
  have hs:|s| ≤ S:=by
    have hHp:H/d.p ≤ H:=div_le_self hH d.hp.le
    have hh:|s| ≤ |s₀|+|s-s₀|:=by convert abs_add_le s₀ (s-s₀) using 1; congr 1; ring
    dsimp only [S]
    linarith
  have ha01:1 ≤ A₀:=Real.one_le_exp (by positivity)
  have hb01:1 ≤ B₀:=Real.one_le_exp (by positivity)
  have hA0:|A₀| ≤ E₀:=by
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hB0:|B₀| ≤ E₀:=by
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hbudget:=peak_height_error_budget hp0 hk₀ d.hκ.1 hW hS hH hE.le hCm.le hDa.le
    hA0 hB0 hpk' hAmp hCoU hbu hbv hs hsdiff
  have hnorm:=normalized_pair_height_error_le ha01 hb01 (U xU) (V xV)
    (1+bU₀+s₀/(d.κ*d.p)) (1+bV₀)
  have hlast:|U xU/A₀-(1+bU₀+s₀/(d.κ*d.p))|+|V xV/B₀-(1+bV₀)| ≤
      (4*D)*(Real.log d.p)^2/d.p^2:=by
    calc
      _ ≤ D*W^2/d.p^2:=hnorm.trans hbudget
      _ ≤ D*(4*(Real.log d.p)^2)/d.p^2:=by
        apply div_le_div_of_nonneg_right _ (sq_nonneg d.p)
        apply mul_le_mul_of_nonneg_left _ hD.le
        dsimp only [W]
        nlinarith
      _=(4*D)*(Real.log d.p)^2/d.p^2:=by ring
  convert hlast using 1
  congr 2
  dsimp only [bU₀]
  ring

end PlanarArxiv.Construction
