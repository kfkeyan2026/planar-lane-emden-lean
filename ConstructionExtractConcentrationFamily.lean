import ConstructionPositiveConcentrationFamily
import ConstructionActualConcentrationBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology BoundedContinuousFunction

namespace RadialPower.ReducedEquations
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge CenterSelection
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Forgetting auxiliary construction parameters preserves the identical
positive functions and centers. The lower and exterior bounds are derived
from the actual matched family, rather than supplied as hypotheses. -/
theorem extract_positive_concentration_family {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg η M Cc P : ℝ} {χ : ℝ → ℝ}
    {K : Set (Fin N → E)} {ξstar : Fin N → E}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m)
    (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg)
    (hη : 0 < η) (hM : 0 < M) (hK : IsCompact K)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
    (hχ : Continuous χ)
    (A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ : (p : ℝ) → P ≤ p → Icc k₀ k₁ → K)
    (hsol : ∀ p hp κ,
      ContDiffOn ℝ 2 ((A p hp).correctedU (κ,Ξ p hp κ)) Ω ∧
      ContDiffOn ℝ 2 ((A p hp).correctedV (κ,Ξ p hp κ)) Ω ∧
      (∀ x ∈ Ω, 0 < (A p hp).correctedU (κ,Ξ p hp κ) x ∧
        0 < (A p hp).correctedV (κ,Ξ p hp κ) x) ∧
      (∀ x ∈ frontier Ω, (A p hp).correctedU (κ,Ξ p hp κ) x = 0 ∧
        (A p hp).correctedV (κ,Ξ p hp κ) x = 0) ∧
      ∀ x ∈ Ω,
        -Laplacian.laplacian ((A p hp).correctedU (κ,Ξ p hp κ)) x =
          ((A p hp).correctedV (κ,Ξ p hp κ) x)^p ∧
        -Laplacian.laplacian ((A p hp).correctedV (κ,Ξ p hp κ)) x =
          ((A p hp).correctedU (κ,Ξ p hp κ) x)^((κ : ℝ)*p))
    (hconv : ∀ ε > 0, ∃ Pε : ℝ, P ≤ Pε ∧ ∀ p (hp : P ≤ p), Pε ≤ p →
      ∀ κ, ‖(Ξ p hp κ : Fin N → E)-ξstar‖ < ε) :
    ∃ F : PositiveConcentrationFamily Ω k₀ k₁ ξstar, P ≤ F.P ∧
      ∀ p (hp : P ≤ p), F.P ≤ p → ∀ κ,
        F.U p κ = (A p hp).correctedU (κ,Ξ p hp κ) ∧
        F.V p κ = (A p hp).correctedV (κ,Ξ p hp κ) ∧
        F.centers p κ = (Ξ p hp κ : Fin N → E) := by
  classical
  obtain ⟨Pc, hPc, hcenter⟩ := actual_family_center_U_lower
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hη hM hinside
  let Q := max P Pc
  let U : ℝ → Icc k₀ k₁ → E → ℝ := fun p κ =>
    if hp : P ≤ p then (A p hp).correctedU (κ,Ξ p hp κ) else fun _ => 0
  let V : ℝ → Icc k₀ k₁ → E → ℝ := fun p κ =>
    if hp : P ≤ p then (A p hp).correctedV (κ,Ξ p hp κ) else fun _ => 0
  let centers : ℝ → Icc k₀ k₁ → Fin N → E := fun p κ =>
    if hp : P ≤ p then (Ξ p hp κ : Fin N → E) else ξstar
  have hQP : P ≤ Q := le_max_left _ _
  have hQPc : Pc ≤ Q := le_max_right _ _
  have hU (p : ℝ) (hp : P ≤ p) (κ : Icc k₀ k₁) :
      U p κ = (A p hp).correctedU (κ,Ξ p hp κ) := dif_pos hp
  have hV (p : ℝ) (hp : P ≤ p) (κ : Icc k₀ k₁) :
      V p κ = (A p hp).correctedV (κ,Ξ p hp κ) := dif_pos hp
  have hc (p : ℝ) (hp : P ≤ p) (κ : Icc k₀ k₁) :
      centers p κ = (Ξ p hp κ : Fin N → E) := dif_pos hp
  refine ⟨{ P := Q, hP := hPc.trans_le hQPc, U := U, V := V, centers := centers
            regularity := ?_, positive := ?_, zeroBC := ?_, equations := ?_
            centers_inside := ?_, centers_tendsto := ?_, center_lower := ?_
            exterior_decay := ?_ }, hQP, ?_⟩
  · intro p hp κ
    have hpp := hQP.trans hp
    rw [hU p hpp κ, hV p hpp κ]
    refine ⟨(hsol p hpp κ).1, (hsol p hpp κ).2.1, ?_, ?_⟩
    · exact ((A p hpp).toCorrection hχ (κ,Ξ p hpp κ)).correctedU_C1.continuousOn
    · exact ((A p hpp).toCorrection hχ (κ,Ξ p hpp κ)).correctedV_C1.continuousOn
  · intro p hp κ
    have hpp := hQP.trans hp
    rw [hU p hpp κ, hV p hpp κ]
    exact (hsol p hpp κ).2.2.1
  · intro p hp κ
    have hpp := hQP.trans hp
    rw [hU p hpp κ, hV p hpp κ]
    exact (hsol p hpp κ).2.2.2.1
  · intro p hp κ
    have hpp := hQP.trans hp
    rw [hU p hpp κ, hV p hpp κ]
    exact (hsol p hpp κ).2.2.2.2
  · intro p hp κ i
    rw [hc p (hQP.trans hp) κ]
    exact hinside _ (Ξ p (hQP.trans hp) κ).property i (mem_ball_self (by positivity))
  · intro ε hε
    obtain ⟨Pε, _hPε, hεconv⟩ := hconv ε hε
    refine ⟨max Q Pε, le_max_left _ _, ?_⟩
    intro p hp κ
    have hpp := hQP.trans ((le_max_left _ _).trans hp)
    rw [hc p hpp κ]
    exact hεconv p hpp ((le_max_right _ _).trans hp) κ
  · refine ⟨1/2, by norm_num, ?_⟩
    intro p hp κ i
    have hpp := hQP.trans hp
    rw [hU p hpp κ, hc p hpp κ]
    have ht := hcenter p (hQPc.trans hp) (A p hpp) (κ,Ξ p hpp κ) i
    simpa only [(A p hpp).hdx (κ,Ξ p hpp κ)] using ht
  · intro r hr
    obtain ⟨Pr,C,_hPr,hC,hext⟩ := actual_family_exterior_U_bound
      hΩ hb hgraph hJ hk₀ hk hm hρ hH hK hinside hη hM hr
    refine ⟨max Q Pr, C, le_max_left _ _, hC, ?_⟩
    intro p hp κ x hx hfar
    have hpp := hQP.trans ((le_max_left _ _).trans hp)
    rw [hU p hpp κ]
    apply hext p ((le_max_right _ _).trans hp) (A p hpp) (κ,Ξ p hpp κ) x hx
    intro i
    simpa only [(A p hpp).hdx (κ,Ξ p hpp κ), hc p hpp κ] using hfar i
  · intro p hp _hpQ κ
    exact ⟨hU p hp κ, hV p hp κ, hc p hp κ⟩

end RadialPower.ReducedEquations
