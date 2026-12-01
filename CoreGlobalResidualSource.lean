import NonlinearClosedBackground
import TransportCorrectionForcingBounds
import ReducedRescaledTestingWeight

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Metric
open scoped Topology BigOperators
namespace RadialPower.CoreGlobal
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  Residual ProjectionCell ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual signed residuals have the original pointwise weighted source
bound, with constants selected before every background and physical point. -/
theorem actual_residual_pointwise_bound {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u σ η ρ H Cg Cr : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hσ : 0 ≤ σ) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃P C : ℝ,0 < P ∧ 0 < C ∧
      ∀d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      ∀x∈Ω, |d.residualU x|+|d.residualV x| ≤
        (C*(Real.exp (-(d.p*concentrationRate d.κ)))^η/d.p)*
          residualWeight σ (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ x := by
  obtain ⟨P,C,hP,hC,h⟩ := uniform_actual_residual_bound hΩ hb hg hJ hk₀ hk hm hσ
    hη hη1 hηm hρ hH hCg hCr hK hinside hsep
  refine ⟨P,C,hP,hC,?_⟩
  intro d hp x hx
  have hr := (h d.p d.κ hp d.hκ).2.2 d.hp d.hq d.ξ d.hξ d.z d.hz d.RU d.RV
    d.hspec d.hmatch (fun i y hy=>⟨d.herr i y hy,d.hrem i y hy⟩)
  have hw : 0 < residualWeight σ
      (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ x :=
    zero_lt_one.trans_le (residualWeight_bounds σ _ d.ξ (fun _=>Real.exp_pos _) x).1
  rw [d.residual_eq_original.1 hx,d.residual_eq_original.2 hx]
  exact (TransportCorrection.pair_abs_le_starGauge_mul hr.1 hr.2.1 hx hw).trans
    (mul_le_mul_of_nonneg_right hr.2.2 hw.le)

/-- A fixed rescaled radius gives genuine closed physical balls inside the
original domain for all sufficiently large parameters, uniformly in centers. -/
theorem actual_inner_closed_balls {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hρ : 0 < ρ)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω) {R : ℝ} (hR : 0 < R) :
    ∃P : ℝ,0 < P ∧ ∀d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,
      P ≤ d.p → ∀i,closedBall (d.ξ i)
        (R*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1)))⊆Ω := by
  obtain ⟨P,hP,h⟩ := ReducedEquations.actual_matching_scale_inner_ball
    (hΩ:=hΩ) (hb:=hb) (hgraph:=hg) (H:=H) (Cg:=Cg) (Cr:=Cr) (m:=m) (K:=K)
    hk₀ hk hρ hR
  refine ⟨P,hP,?_⟩
  intro d hp i x hx
  apply hinside d.ξ d.hξ i
  rw [mem_ball]
  have hx' := mem_closedBall.mp hx
  have hs := h d hp i
  rw [mul_comm] at hs
  exact (hx'.trans hs).trans_lt (by linarith)

end RadialPower.CoreGlobal
