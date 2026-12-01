import NonlinearCoreSecondBound
import PaperResidualActualNormalization
import ProjectionParameterShift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open RadialPower RadialPower.Residual
open PlanarPDE.NormalizedBoundary
open Set RadialShooting
open scoped BigOperators
namespace PlanarArxiv.Construction
open Matching ProjectionCell MatchingGreen Geometric
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual matched sums, with precisely the proved geometric error and
projection remainder, satisfy the physical second-derivative bound throughout
the whole perturbation interval. No derivative decay is assumed here. -/
theorem uniform_actual_core_second_derivative {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u R E Cg Cr C₀ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hR : 0 ≤ R) (hE : 0 ≤ E) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    (hC₀ : 0 ≤ C₀) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → 2 < p ∧ 2 < κ*p ∧
      ∀ hp : 1 < p, ∀ hq : 1 < κ*p, ∀ ξ : Fin n → Plane, ∀ z : Fin n → ℝ×ℝ,
      (∀ j, |(z j).1| ≤ E ∧ |(z j).2| ≤ E) → ∀ RU RV : Fin n → Plane → ℝ,
      matchingSystem p κ (canonicalRobin hΩ hΩb hgraph)
        (fun x y => canonicalGreen hΩ hΩb hgraph (x,y)) ξ z = 0 →
      ∀ i : Fin n, ∀ x ∈ Metric.ball (ξ i) R,
      let L := p*concentrationRate κ+(z i).1
      let δ := Real.exp (-L)
      let ε := Real.exp (-(p*concentrationRate κ))
      let r := δ⁻¹*‖x-ξ i‖
      |actualErrorU hΩ hΩb hgraph p κ ξ z i x|+
        |actualErrorV hΩ hΩb hgraph p κ ξ z i x| ≤ Cg*‖x-ξ i‖ →
      |localRemainderU hΩ hΩb hgraph p κ hp hq ξ z RU i x|+
        |localRemainderV hΩ hΩb hgraph p κ hp hq ξ z RV i x| ≤ Cr*ε^(m-2)/p →
      ∀ hV hU : ℝ, |hV| ≤ C₀/p → |hU| ≤ C₀/p →
      δ^2*(|deriv (deriv (fun t : ℝ => (max t 0)^p))
          ((∑ j, matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j x)+hV)|+
        |deriv (deriv (fun t : ℝ => (max t 0)^(κ*p)))
          ((∑ j, matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j x)+hU)|) ≤
        C*p*(1+r)^(-m) := by
  obtain ⟨K,hK,hNorm⟩ := uniform_actual_normalized_bounds (n:=n) hΩ hΩb hgraph hk₀ hk hE hCg hCr
  obtain ⟨P₀,C,hP₀,hC,hPhys⟩ := uniform_core_second_derivative
    hJ hk₀ hk hm hR hK.le hE hC₀
  obtain ⟨P₁,_hP₁,hShift⟩ := hJ.uniform_shift hk₀ hk hE
  refine ⟨max P₀ (max P₁ (max 3 (3/k₀))),C,hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ hpP hκ
  have hp₀ : P₀ ≤ p := (le_max_left _ _).trans hpP
  have hp₁ : P₁ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hp3 : 3 ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))
  have hpK : 3/k₀ ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))
  have hq3 : 3 ≤ κ*p := by
    have hh : 3 ≤ p*k₀ := (div_le_iff₀ hk₀).mp hpK
    nlinarith [mul_nonneg (sub_nonneg.mpr hκ.1) (show 0 ≤ p by linarith)]
  refine ⟨by linarith,by linarith,?_⟩
  intro hp hq ξ z hz RU RV hmatch i x hxR
  dsimp only
  intro he hr hV hU hhV hhU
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
  have heBound := hNorm p κ (by linarith) (by linarith) hκ hp hq ξ z RU RV i (hz i).1 x (m-2) he hr
  have heU : |eU| ≤ K*(δ*r+ε^(m-2)) := by simpa only [hdr,eU,ε] using heBound.1
  have heV : |eV| ≤ K*(δ*r+ε^(m-2)) := by simpa only [hdr,eV,ε] using heBound.2
  have hs := hShift p κ (z i).2 hp₁ hκ (hz i).2
  have hb := (hPhys p κ _ (z i).1 hp₀ hκ hs (hz i).1).2.2
    (matchedProfile p κ (z i).2 hp hq) r eV eU hV hU hr0 hrR heV heU hhV hhU
  have hf := actual_normalized_formulas hΩ hΩb hgraph p κ hp hq ξ z RU RV hmatch i x
  dsimp only at hb hf
  dsimp [r,δ,L,eV,eU] at hb
  rw [←hf.2,←hf.1] at hb
  exact hb

end PlanarArxiv.Construction
