import CoreGlobalActualCorePotential
import ResidualGlobalPotential
import ResidualExteriorUniform
import ResidualExteriorPowerBound
import NonlinearClosedBackground

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators
namespace RadialPower.CoreGlobal
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  Residual ProjectionCell ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A nonnegative exterior remainder, supported outside the fixed cores. -/
def roughExteriorRemainder {N : ℕ} (p ρ : ℝ) (ξ : Fin N → E) (x : E) : ℝ :=
  if ∀i,ρ ≤ ‖x-ξ i‖ then 1/p else 0

theorem roughExteriorRemainder_bounds {N : ℕ} {p : ℝ} (hp : 0 < p)
    (ρ : ℝ) (ξ : Fin N → E) (x : E) :
    0 ≤ roughExteriorRemainder p ρ ξ x ∧ roughExteriorRemainder p ρ ξ x ≤ 1/p := by
  unfold roughExteriorRemainder
  split_ifs
  · exact ⟨by positivity,le_rfl⟩
  · exact ⟨le_rfl,by positivity⟩

/-- Actual first-power coefficients along every physical perturbation of
size C0/p retain the full finite-profile tail exponent m. The exterior
remainder is derived from the actual C/p background and superexponential
power decay; no potential majorant is an input. -/
theorem actual_rough_shifted_potential_tail {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr C₀ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    (hC₀ : 0 ≤ C₀) {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω) :
    ∃P C : ℝ,0 < P ∧ 0 < C ∧
      ∀d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      ∀x∈Ω,∀hV hU : ℝ,|hV| ≤ C₀/d.p → |hU| ≤ C₀/d.p →
      d.p*(max (d.sumV x+hV) 0)^(d.p-1)+
        (d.κ*d.p)*(max (d.sumU x+hU) 0)^(d.κ*d.p-1) ≤
      C*(∑j,potentialBubbleTail m (Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) (d.ξ j) x)+
        roughExteriorRemainder d.p ρ d.ξ x := by
  classical
  obtain ⟨PC,C,hPC,hC,hcore⟩ := uniform_actual_core_shifted_potential (n:=N)
    hΩ hb hg hJ hk₀ hk hm (show 0 ≤ 3*ρ by positivity) hH hCg hCr hC₀
  obtain ⟨PE,B,_hPE,hB,hext⟩ := uniform_actual_projected_sums_exterior
    hΩ hb hg hJ hk₀ hk hm hρ hH hK hinside
  obtain ⟨PS,_hPS,hsmall⟩ := uniform_small_pair_powers_potentials
    (C:=B+2*C₀) (M:=0) (by positivity) hk₀ (by norm_num)
  refine ⟨max PC (max PE PS),C,hPC.trans_le (le_max_left _ _),hC,?_⟩
  intro d hp x hx hV hU hhV hhU
  have hpC : PC ≤ d.p := (le_max_left _ _).trans hp
  have hpE : PE ≤ d.p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpS : PS ≤ d.p := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
  have hp0 : 0 < d.p := zero_lt_one.trans d.hp
  have hT (j : Fin N) : 0 ≤ potentialBubbleTail m
      (Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) (d.ξ j) x := by
    dsimp [potentialBubbleTail]
    positivity
  have hsum : 0 ≤ C*(∑j,potentialBubbleTail m
      (Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) (d.ξ j) x) :=
    mul_nonneg hC.le (Finset.sum_nonneg (fun j _=>hT j))
  by_cases haway : ∀i,ρ ≤ ‖x-d.ξ i‖
  · rw [roughExteriorRemainder,if_pos haway]
    have hbnd := ((hext d.p d.κ hpE d.hκ).2.2 d.hp d.hq d.ξ d.hξ d.z d.RU d.RV d.hz d.hspec
      x (subset_closure hx) haway).2.2
    change |d.sumU x|+|d.sumV x| ≤ B/d.p at hbnd
    have hmax (b h : ℝ) : max (b+h) 0 ≤ |b|+|h| :=
      max_le ((le_abs_self _).trans (abs_add_le _ _)) (by positivity)
    have hpair : max (d.sumU x+hU) 0+max (d.sumV x+hV) 0 ≤ (B+2*C₀)/d.p := by
      have h1 := hmax (d.sumU x) hU
      have h2 := hmax (d.sumV x) hV
      have hr : (B+2*C₀)/d.p=B/d.p+2*(C₀/d.p) := by ring
      rw [hr]
      linarith
    have hs := ((hsmall d.p d.κ hpS d.hκ).2.2
      (max (d.sumU x+hU) 0) (max (d.sumV x+hV) 0)
      (le_max_right _ _) (le_max_right _ _) hpair).2.2.2
    simp only [Real.rpow_zero,one_mul] at hs
    have he : Real.exp (-d.p) ≤ 1/d.p := by
      simpa only [Real.rpow_zero,one_mul] using epsilon_exp_remainder_le_inverse_p hp0 d.κ 0
    exact hs.trans (he.trans (le_add_of_nonneg_left hsum))
  · rw [roughExteriorRemainder,if_neg haway,add_zero]
    push Not at haway
    obtain ⟨i,hi⟩ := haway
    have hxCore : x∈ball (d.ξ i) (3*ρ) := by
      rw [mem_ball,dist_eq_norm]
      linarith
    have hh := (hcore d.p d.κ hpC d.hκ).2.2 d.hp d.hq d.ξ d.z d.hz d.RU d.RV d.hmatch i x hxCore
      (d.herr i x hxCore) (d.hrem i x hxCore) hV hU hhV hhU
    let δ := Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
    have hδ : 0 < δ := Real.exp_pos _
    have habs : δ^2*(d.p*(max (d.sumV x+hV) 0)^(d.p-1)+
        (d.κ*d.p)*(max (d.sumU x+hU) 0)^(d.κ*d.p-1)) ≤ C*(1+δ⁻¹*‖x-d.ξ i‖)^(-m) := by
      apply le_trans (mul_le_mul_of_nonneg_left
        (add_le_add (le_abs_self _) (le_abs_self _)) (sq_nonneg δ))
      exact hh
    have hsingle : d.p*(max (d.sumV x+hV) 0)^(d.p-1)+
        (d.κ*d.p)*(max (d.sumU x+hU) 0)^(d.κ*d.p-1) ≤ C*potentialBubbleTail m δ (d.ξ i) x := by
      calc
        _ ≤ (C*(1+δ⁻¹*‖x-d.ξ i‖)^(-m))/δ^2 :=
          (le_div_iff₀ (sq_pos_of_pos hδ)).mpr (by simpa only [mul_comm] using habs)
        _ = _ := by
          dsimp [potentialBubbleTail]
          simp only [div_eq_mul_inv,mul_comm (‖x-d.ξ i‖) δ⁻¹]
          ring
    exact hsingle.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _=>hT j) (Finset.mem_univ i)) hC.le)

end RadialPower.CoreGlobal
