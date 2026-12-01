import IndividualPeaksCriticalLocalization
import PaperIndividualPeaksOuterAnnulus
import PaperIndividualPeaksMiddleAnnulus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open RadialPower.IndividualPeaks
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric RadialShooting
open scoped Topology
namespace PlanarArxiv.Construction
open LinearInverse NonlinearFixedPoint ProjectionCell Residual Geometric Matching MatchingGreen
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Every actual critical point in a fixed physical core lies in any
prescribed positive rescaled core once p is large enough. The whole annulus,
including the transition from fixed to expanding rescaled radii, is covered. -/
theorem actual_critical_point_localization {N : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀:0 < α₀) (hα₀1:α₀ < 1)
    {k₀ k₁ m l u ρ H Cg Cr σ η Ccorr r₀ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N→Plane)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ→ℝ} (hχb : ∀s,|χ s|≤1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone : ∀s,0 ≤ s → s ≤ ρ → χ s=1) (hcut : ∀s,3*ρ ≤ s → χ s=0)
    (hCcorr : 0 < Ccorr) (hr₀ : 0 < r₀) :
    ∃ρs P : ℝ,0 < ρs ∧ ρs ≤ ρ/2 ∧ 0 < P ∧
      ∀d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
      P ≤ d.p → ∀a : ActualNonlinearCorrection d χ η Ccorr,∀i,
      let δ:=Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
      (∀x, r₀*δ ≤ ‖x-d.ξ i‖ → ‖x-d.ξ i‖ ≤ ρs →
        fderiv ℝ (fun z=>d.sumU z+a.φ z) x (x-d.ξ i) < 0 ∧
        fderiv ℝ (fun z=>d.sumV z+a.ψ z) x (x-d.ξ i) < 0) ∧
      (∀x∈closedBall (d.ξ i) ρs,
        fderiv ℝ (fun z=>d.sumU z+a.φ z) x=0 → ‖x-d.ξ i‖ < r₀*δ) ∧
      (∀x∈closedBall (d.ξ i) ρs,
        fderiv ℝ (fun z=>d.sumV z+a.ψ z) x=0 → ‖x-d.ξ i‖ < r₀*δ) := by
  obtain ⟨R,ρs,Po,hR,hρs,hρsρ,hPo,houter⟩ := actual_corrected_outer_annulus
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm
    hχb (hχ.of_le (by norm_num)) hnear hCcorr
  obtain ⟨Pm,hPm,hmiddle⟩ := actual_corrected_middle_annulus
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ hnear hone hcut hCcorr hr₀ (zero_lt_one.trans_le hR)
  refine ⟨ρs,Po+Pm,hρs,hρsρ,by positivity,?_⟩
  intro d hp a i δ
  have hpO : Po ≤ d.p := by linarith
  have hpM : Pm ≤ d.p := by linarith
  have hδ : 0 < δ := Real.exp_pos _
  have hnegative (x : Plane) (hx : r₀*δ ≤ ‖x-d.ξ i‖) (hxρs : ‖x-d.ξ i‖ ≤ ρs) :
      fderiv ℝ (fun z=>d.sumU z+a.φ z) x (x-d.ξ i) < 0 ∧
      fderiv ℝ (fun z=>d.sumV z+a.ψ z) x (x-d.ξ i) < 0 := by
    by_cases hlarge : R*δ ≤ ‖x-d.ξ i‖
    · exact houter d hpO a i x hlarge hxρs
    · let y : Plane := δ⁻¹ • (x-d.ξ i)
      have hy : δ•y=x-d.ξ i := by
        simp only [y,smul_smul,mul_inv_cancel₀ hδ.ne',one_smul]
      have he : d.ξ i+δ•y=x := by rw [hy]; abel
      have hn : ‖y‖=‖x-d.ξ i‖/δ := by
        simp only [y,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hδ]
        ring
      have hy0 : r₀ ≤ ‖y‖ := by rw [hn]; exact (le_div_iff₀ hδ).mpr hx
      have hyR : ‖y‖ ≤ R := by
        rw [hn]
        exact (div_le_iff₀ hδ).mpr (le_of_lt (lt_of_not_ge hlarge))
      have hh := hmiddle d hpM a i y hy0 hyR
      change fderiv ℝ (fun z=>d.sumU z+a.φ z) (d.ξ i+δ•y) (δ•y) < 0 ∧
        fderiv ℝ (fun z=>d.sumV z+a.ψ z) (d.ξ i+δ•y) (δ•y) < 0 at hh
      rw [he,hy] at hh
      exact hh
  refine ⟨hnegative,?_,?_⟩
  · intro x hx hzero
    by_contra hn
    have hh := (hnegative x (le_of_not_gt hn)
      (by simpa only [mem_closedBall,dist_eq_norm] using hx)).1
    rw [hzero,zero_apply] at hh
    exact lt_irrefl _ hh
  · intro x hx hzero
    by_contra hn
    have hh := (hnegative x (le_of_not_gt hn)
      (by simpa only [mem_closedBall,dist_eq_norm] using hx)).2
    rw [hzero,zero_apply] at hh
    exact lt_irrefl _ hh

end PlanarArxiv.Construction
