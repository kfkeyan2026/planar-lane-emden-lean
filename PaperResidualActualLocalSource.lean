import PaperResidualActualNormalization
import PaperActualProjectedPotentialC1
import ResidualPhysicalWeighted
import ProjectionParameterShift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set RadialShooting
open scoped BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Residual RadialPower.LinearInverse
open PlanarPDE.NormalizedBoundary
open Matching ProjectionCell MatchingGreen Geometric ProjectionWeak
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual ordinary power of the projected sum differs from the own
positive-part cell source by the weighted small quantity. The geometric
inputs are exactly the unnormalized errors of 2.16; no nonlinear source
estimate or positivity assumption is supplied. -/
theorem uniform_actual_local_source {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u σ η R E Cg Cr : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hσ : 0 ≤ σ) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    (hR : 0 ≤ R) (hE : 0 ≤ E) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → 2 ≤ p ∧ 2 ≤ κ*p ∧
      ∀ hp : 1 < p, ∀ hq : 1 < κ*p, ∀ ξ : Fin n → Plane, ∀ z : Fin n → ℝ×ℝ,
      (∀ j, |(z j).1| ≤ E ∧ |(z j).2| ≤ E) → ∀ RU RV : Fin n → Plane → ℝ,
      (∀ j,
        IsH01Poisson Ω (fun x => (max (matchedCellV p κ hp hq ξ z j x) 0)^p)
          (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j) ∧
        IsH01Poisson Ω (fun x => (max (matchedCellU p κ hp hq ξ z j x) 0)^(κ*p))
          (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j) ∧
        ContDiffOn ℝ 2 (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j) (closure Ω) ∧
        ContDiffOn ℝ 2 (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j) (closure Ω) ∧
        EqOn (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j) (fun _ => 0) (frontier Ω) ∧
        EqOn (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j) (fun _ => 0) (frontier Ω)) →
      matchingSystem p κ (canonicalRobin hΩ hΩb hgraph)
        (fun x y => canonicalGreen hΩ hΩb hgraph (x,y)) ξ z = 0 →
      ∀ i : Fin n, ∀ x ∈ Ω, x ∈ Metric.ball (ξ i) R →
      let L := p*concentrationRate κ+(z i).1
      let δ := Real.exp (-L)
      let ε := Real.exp (-(p*concentrationRate κ))
      let r := δ⁻¹*‖x-ξ i‖
      |actualErrorU hΩ hΩb hgraph p κ ξ z i x|+
        |actualErrorV hΩ hΩb hgraph p κ ξ z i x| ≤ Cg*‖x-ξ i‖ →
      |localRemainderU hΩ hΩb hgraph p κ hp hq ξ z RU i x|+
        |localRemainderV hΩ hΩb hgraph p κ hp hq ξ z RV i x| ≤ Cr*ε^(m-2)/p →
      (|(∑ j, matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j x)^p-
          (max (matchedCellV p κ hp hq ξ z i x) 0)^p|+
        |(∑ j, matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j x)^(κ*p)-
          (max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p)|)/
        (1/(δ^2*(1+r)^(2+σ))) ≤ C*ε^η/p := by
  obtain ⟨K,hK,hNorm⟩ := uniform_actual_normalized_bounds (n:=n) hΩ hΩb hgraph hk₀ hk hE hCg hCr
  obtain ⟨P₀,C,hP₀,hC,hPhys⟩ := uniform_physical_source_perturbation
    hJ hk₀ hk hm hσ hη hη1 hηm hR hK.le hE
  obtain ⟨P₁,_hP₁,hShift⟩ := hJ.uniform_shift hk₀ hk hE
  refine ⟨max P₀ (max P₁ (max 2 (2/k₀))),C,hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ hpP hκ
  have hp₀ : P₀ ≤ p := (le_max_left _ _).trans hpP
  have hp₁ : P₁ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hp2 : 2 ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))
  have hpK : 2/k₀ ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))
  have hq2 : 2 ≤ κ*p := by
    have hh : 2 ≤ p*k₀ := (div_le_iff₀ hk₀).mp hpK
    nlinarith [mul_nonneg (sub_nonneg.mpr hκ.1) (show 0 ≤ p by linarith)]
  refine ⟨hp2,hq2,?_⟩
  intro hp hq ξ z hz RU RV hspec hmatch i x hx hxR
  dsimp only
  intro he hr
  let L := p*concentrationRate κ+(z i).1
  let δ := Real.exp (-L)
  let ε := Real.exp (-(p*concentrationRate κ))
  let r := δ⁻¹*‖x-ξ i‖
  let eU := actualNormalizedU hΩ hΩb hgraph p κ hp hq ξ z RU i x
  let eV := actualNormalizedV hΩ hΩb hgraph p κ hp hq ξ z RV i x
  have hδ : 0 < δ := Real.exp_pos _
  have hdr : δ*r = ‖x-ξ i‖ := by dsimp [r]; field_simp
  have hr0 : 0 ≤ r := mul_nonneg (inv_nonneg.mpr hδ.le) (norm_nonneg _)
  have hrR : r ≤ R/δ := by
    apply (le_div_iff₀ hδ).mpr
    rw [mul_comm r δ,hdr]
    exact (show ‖x-ξ i‖ < R by simpa only [Metric.mem_ball,dist_eq_norm] using hxR).le
  have heBound := hNorm p κ hp2 hq2 hκ hp hq ξ z RU RV i (hz i).1 x (m-2) he hr
  have heU : |eU| ≤ K*(δ*r+ε^(m-2)) := by simpa only [hdr,eU,ε] using heBound.1
  have heV : |eV| ≤ K*(δ*r+ε^(m-2)) := by simpa only [hdr,eV,ε] using heBound.2
  have hs := hShift p κ (z i).2 hp₁ hκ (hz i).2
  have hb := (hPhys p κ _ (z i).1 hp₀ hκ hs (hz i).1).2.2
    (matchedProfile p κ (z i).2 hp hq) r eV eU hr0 hrR heV heU
  have hf := actual_normalized_formulas hΩ hΩb hgraph p κ hp hq ξ z RU RV hmatch i x
  have hn := actual_projected_sums_nonnegative hΩ hΩb hgraph p κ hp hq ξ z RU RV hspec x (subset_closure hx)
  dsimp only at hb hf hn
  dsimp [r,δ,L,eV,eU] at hb
  rw [←hf.2,←hf.1,hn.2.2.1,hn.2.2.2] at hb
  simpa only [matchedCellV,matchedCellU,ε] using hb

end PlanarArxiv.Construction
