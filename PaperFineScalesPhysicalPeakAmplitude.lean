import FineScalesPhysicalPeakAmplitude
import PaperFineScalesPeakAmplitude

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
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

theorem actual_physical_peak_heights_match_amplitudes {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀:0 < α₀) (hα₀1:α₀ < 1)
    {k₀ k₁ m l u ρ H Cg Cr σ η C₀:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N → E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ → ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone:∀s,0 ≤ s → s ≤ ρ → χ s=1) (hcut:∀s,3*ρ ≤ s → χ s=0)
    (hC₀:0 < C₀) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      ∀a:ActualNonlinearCorrection d χ η C₀,∀i:Fin N,
        let L:=d.p*concentrationRate d.κ+(d.z i).1
        let δ:=Real.exp (-L)
        let A:=amplitudeU d.p (d.κ*d.p) L
        let B:=amplitudeV d.p (d.κ*d.p) L
        let ε:=Real.exp (-(d.p*concentrationRate d.κ))
        let s:=massRatioParameter globalSolution d.κ+(d.z i).2/d.p
        let U:=fun x:E=>d.sumU x+a.φ x
        let V:=fun x:E=>d.sumV x+a.ψ x
        ∀xU xV:E,‖xU-d.ξ i‖ ≤ δ → ‖xV-d.ξ i‖ ≤ δ → U (d.ξ i) ≤ U xU → V (d.ξ i) ≤ V xV →
          |U xU-A*(1+s/(d.κ*d.p))|+|V xV-B| ≤ C*ε^η := by
  obtain ⟨P,C,hP,hC,h⟩:=actual_peak_heights_match_amplitudes
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hC₀ (show (0:ℝ)<1 by norm_num)
  refine ⟨P,C,hP,hC,?_⟩
  intro d hp a i L δ A B ε s U V xU xV hxU hxV hmaxU hmaxV
  have hδ:0 < δ:=Real.exp_pos _
  have hA:0 < A:=Real.exp_pos _
  have hB:0 < B:=Real.exp_pos _
  have hp0:0 < d.p:=zero_lt_one.trans d.hp
  have hq0:0 < d.κ*d.p:=zero_lt_one.trans d.hq
  let T:=fun x:E=>δ⁻¹•(x-d.ξ i)
  have hT (x:E):d.ξ i+δ•T x=x:=by
    simp only [T,smul_smul,mul_inv_cancel₀ hδ.ne',one_smul]
    abel
  have hmem (x:E) (hx:‖x-d.ξ i‖ ≤ δ):T x∈closedBall (0:E) 1:=by
    rw [mem_closedBall,dist_zero_right]
    have hn:‖T x‖=‖x-d.ξ i‖/δ:=by
      simp only [T,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hδ]
      ring
    rw [hn]
    exact (div_le_one hδ).mpr hx
  have hmU:(d.κ*d.p)*((d.sumU (d.ξ i+δ•(0:E))+a.φ (d.ξ i+δ•(0:E)))/A-1) ≤
      (d.κ*d.p)*((d.sumU (d.ξ i+δ•T xU)+a.φ (d.ξ i+δ•T xU))/A-1):=by
    simp only [smul_zero,add_zero,hT]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (div_le_div_of_nonneg_right hmaxU hA.le) 1) hq0.le
  have hmV:d.p*((d.sumV (d.ξ i+δ•(0:E))+a.ψ (d.ξ i+δ•(0:E)))/B-1) ≤
      d.p*((d.sumV (d.ξ i+δ•T xV)+a.ψ (d.ξ i+δ•T xV))/B-1):=by
    simp only [smul_zero,add_zero,hT]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (div_le_div_of_nonneg_right hmaxV hB.le) 1) hp0.le
  have hh:=h d hp a i (T xU) (T xV) (hmem xU hxU) (hmem xV hxV) hmU hmV
  change |U (d.ξ i+δ•T xU)-A*(1+s/(d.κ*d.p))|+
    |V (d.ξ i+δ•T xV)-B| ≤ C*ε^η at hh
  simpa only [hT] using hh

end PlanarArxiv.Construction
