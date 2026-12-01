import FirstCorrectionActualZeroSelection
import FirstCorrectionSingleThreshold

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.TransportCorrection
open Matching MatchingGreen ProjectionCell ReducedC1 ReducedEquations
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Config" => Fin 1 → E

/-- Select a zero of the supplied actual one-center family, then prove its
strong exponential location using that same family's sharp C0 remainder.
All continuity, force approximation, and zero-existence inputs are furnished
by the actual refined family; the selected center is never replaced. -/
theorem actual_refined_single_center_selection {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H₀ Cg m η Ccorr C B b P₀ : ℝ} {χ : ℝ→ℝ}
    {K : Set Config} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations 1 Ω)
    (hk₀ : 0 < k₀) (hP₀ : 0 < P₀) (hC : 0 < C) (hηm : η ≤ m-2)
    (A : (p:ℝ)→P₀≤p→ActualRefinedForceFamily hΩ hb hg
      k₀ k₁ ρ H₀ Cg m η Ccorr C B b p χ K)
    {ξstar : Config} (hstar : ξstar∈interior K)
    (L : Config≃L[ℝ]Config)
    (hHess : HasFDerivAt (canonicalInteractionGradient hΩ hb hg)
      L.toContinuousLinearMap ξstar)
    (hcrit : canonicalInteractionGradient hΩ hb hg ξstar=0) :
    ∃(P Cnear Cexp:ℝ)(hPP₀:P₀≤P),0 < P ∧ 0 < Cnear ∧ 0 < Cexp ∧
      DeGiorgi.smoothGradField (canonicalRobin hΩ hb hg) (ξstar 0)=0 ∧
      ∃Ξ:(p:ℝ)→P≤p→Icc k₀ k₁→K,
      ∀p (hp:P≤p) (κ:Icc k₀ k₁),
        let ξ:Config:=Ξ p hp κ
        let ε:=Real.exp (-(p*concentrationRate κ))
        (A p (hPP₀.trans hp)).F κ ξ=0 ∧
        ‖ξ-ξstar‖ ≤ Cnear/p ∧
        ‖WithLp.toLp 2 ξ-WithLp.toLp 2 ξstar‖ ≤ Cnear/p ∧
        (‖ξ-ξstar‖ ≤ Cexp*(ε^(m-2)+p*ε^η) ∧
         ‖ξ 0-ξstar 0‖ ≤ Cexp*(ε^(m-2)+p*ε^η)) ∧
        (‖ξ-ξstar‖ ≤ Cexp*p*ε^η ∧ ‖ξ 0-ξstar 0‖ ≤ Cexp*p*ε^η) := by
  classical
  obtain ⟨Pz,Cnear,hPz₀,hPz,hCn,Ξ,hΞ⟩ := actual_refined_family_zero_selection
    hΩ hb hg hK hsub hk₀ hP₀ hC A hstar L hHess hcrit
  obtain ⟨Pe,Cexp,_hPe,hCe,hcritical,hExp⟩ := actual_single_center_exponential_location
    (Cnear:=Cnear) hΩ hb hg hK hsub (hsub (interior_subset hstar)) L hcrit hHess hC hηm
  let P:=max Pz Pe
  have hPPz:Pz≤P:=le_max_left _ _
  have hPPe:Pe≤P:=le_max_right _ _
  have hPP₀:P₀≤P:=hPz₀.trans hPPz
  let Ξfinal: (p:ℝ)→P≤p→Icc k₀ k₁→K:=fun p hp κ=>Ξ p (hPPz.trans hp) κ
  refine ⟨P,Cnear,Cexp,hPP₀,hPz.trans_le hPPz,hCn,hCe,hcritical,Ξfinal,?_⟩
  intro p hp κ
  let Ap:=A p (hPP₀.trans hp)
  let ξ:Config:=Ξfinal p hp κ
  have hselect := hΞ p (hPPz.trans hp) κ
  have hzero:Ap.F κ ξ=0:=hselect.1
  have hnear:‖ξ-ξstar‖≤Cnear/p:=hselect.2.1
  have hκ:0<(κ:ℝ):=hk₀.trans_le κ.property.1
  have hstrong := hExp p κ ρ (hPPe.trans hp) (Ap.hp κ) (Ap.hq κ) hκ
    (Ap.Zm κ) (Ap.uf κ) (Ap.vf κ)
    (by simpa only [Ap.normalized_eq κ] using Ap.error_C1 κ)
    (by simpa only [Ap.normalized_eq κ] using Ap.error_C0 κ)
    ξ (Ξfinal p hp κ).property hnear
    (by simpa only [Ap.normalized_eq κ] using hzero)
  exact ⟨hzero,hnear,hselect.2.2,hstrong⟩

end RadialPower.TransportCorrection

