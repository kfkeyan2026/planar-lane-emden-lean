import PolynomialUniquenessOriginalStatement
import CoreGlobalActualEstimate
import CoreAccuracyCoreBound
import CoreAccuracyConstructedMembership
import CoreAccuracyArchonThreshold

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.CoreAccuracy
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionCell TransportCorrection ReducedEquations TubeModulation TubeUniqueness
  ProjectionBoundaryRegularity.ClassicalBridge LinearBarrier CoreGlobal
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original rough global bound and the finer open-core bound, about one
and the same actual background. Each pair norm is the sum of its component
norms; the core maximum is taken only after those two norms are added. -/
def InActualCoreTube {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η Ccorr Cforce p : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    (A : ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ K)
    (κ : Icc k₀ k₁) (O₀ : Set (Fin N → E)) (C₀ R₀ c₀ : ℝ)
    (z : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) : Prop :=
  ∃ ξ₀ : K, (ξ₀ : Fin N → E) ∈ O₀ ∧
    ‖z.1 - (A.d (κ, ξ₀)).closedU‖ + ‖z.2 - (A.d (κ, ξ₀)).closedV‖ ≤ C₀ / p ∧
    corePairNorm R₀
      (fun i => Real.exp (-(p * concentrationRate κ + ((A.d (κ, ξ₀)).z i).1))) ξ₀
      (closedDatumExtension (z.1 - (A.d (κ, ξ₀)).closedU))
      (closedDatumExtension (z.2 - (A.d (κ, ξ₀)).closedV)) ≤ c₀ / p^2

/-- One actual family and its same selected centers have both membership
and uniqueness in every original rough-global/fine-core neighborhood. -/
def OriginalCoreAccuracySupply {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (k₀ k₁ m η : ℝ) (ξstar : Fin N → E) : Prop :=
  ∃ R ρ : ℝ, ∃ χ : ℝ → ℝ, ∃ H Cg P₀ Ccorr Cforce : ℝ,
    0 < R ∧ 0 < ρ ∧ 0 ≤ H ∧ 0 < Cg ∧ 0 < P₀ ∧ 0 < Ccorr ∧ 0 < Cforce ∧
    IsCompact (closedBall ξstar R) ∧ Convex ℝ (closedBall ξstar R) ∧
    closedBall ξstar R ⊆ admissibleConfigurations N Ω ∧
    ContDiff ℝ ∞ χ ∧ (∀ s, χ s ∈ Icc (0 : ℝ) 1) ∧
    (∀ s, 0 ≤ s → s ≤ ρ → χ s = 1) ∧ (∀ s, 2 * ρ ≤ s → χ s = 0) ∧
    (∀ ξ ∈ closedBall ξstar R, ∀ i, ball (ξ i) (4 * ρ) ⊆ Ω) ∧
    (∀ ξ ∈ closedBall ξstar R, ∀ i j, i ≠ j →
      Disjoint (ball (ξ i) (4 * ρ)) (ball (ξ j) (4 * ρ))) ∧
    ∃ A : (p : ℝ) → P₀ ≤ p → ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg
      m η Ccorr Cforce p χ (closedBall ξstar R),
    ∃ Ξ : (p : ℝ) → P₀ ≤ p → Icc k₀ k₁ → closedBall ξstar R,
      (∀ p hp, Continuous (Ξ p hp)) ∧
      (∀ p hp κ, ((Ξ p hp κ) : Fin N → E) ∈ ball ξstar R ∧
        (A p hp).ambientForce κ (Ξ p hp κ) = 0 ∧
        (∃! ξ : ball ξstar R, (A p hp).ambientForce κ ξ = 0)) ∧
      ∀ C₀ : ℝ, 0 < C₀ → ∃ R₀ : ℝ, 1 < R₀ ∧
      ∀ O₀ : Set (Fin N → E), O₀ ∈ 𝓝 ξstar → IsCompact (closure O₀) →
      closure O₀ ⊆ ball ξstar R →
      ∃ P c₀ : ℝ, P₀ ≤ P ∧ 0 < P ∧ 0 < c₀ ∧
      ∀ p (hp₀ : P₀ ≤ p), P ≤ p → ∀ κ : Icc k₀ k₁,
        let t := (κ, Ξ p hp₀ κ)
        let zstar := (((A p hp₀).d t).closedU, ((A p hp₀).d t).closedV) +
          ((A p hp₀).a t).closedPair
        ((Ξ p hp₀ κ) : Fin N → E) ∈ O₀ ∧
        PositiveClassicalPair Ω p ((κ : ℝ) * p) zstar ∧
        InActualCoreTube (A p hp₀) κ O₀ C₀ R₀ c₀ zstar ∧
        ∀ z, PositiveClassicalPair Ω p ((κ : ℝ) * p) z →
          InActualCoreTube (A p hp₀) κ O₀ C₀ R₀ c₀ z → z = zstar

/-- The actual polynomial-uniqueness family is retained throughout. Core
accuracy is upgraded by the actual comparison estimate, and the constructed
pair belongs to both neighborhoods by its own exponential correction. -/
theorem original_core_accuracy_with_parameters {N : ℕ} [NeZero N] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) (hconn : IsPreconnected Ω)
    {k₀ k₁ m l u σ η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 + σ < m) (hσ : 0 < σ) (hσ2 : σ ≤ 2)
    (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m - 2 - σ)
    {ξstar : Fin N → E} (ha : ξstar ∈ admissibleConfigurations N Ω)
    (L : (Fin N → E) ≃L[ℝ] (Fin N → E))
    (hHess : HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit : canonicalInteractionGradient hΩ hb hg ξstar = 0) :
    OriginalCoreAccuracySupply hΩ hb hg k₀ k₁ m η ξstar := by
  classical
  obtain ⟨R, ρ, χ, H, Cg, P₀, Ccorr, Cforce, hR, hρ, hH, hCg, hP₀, hCc, hCf,
    hK, hConv, hsub, hχinf, hχ01, hχone, hχcut, hinside, hsep, A, Ξ, hΞ, hChosen, hPoly⟩ :=
    original_polynomial_uniqueness_with_parameters hΩ hb hg hconn hJ hk₀ hk hm hσ hσ2
      hη hη1 hηm ha L hHess hcrit
  refine ⟨R, ρ, χ, H, Cg, P₀, Ccorr, Cforce, hR, hρ, hH, hCg, hP₀, hCc, hCf,
    hK, hConv, hsub, hχinf, hχ01, hχone, hχcut, hinside, hsep, A, Ξ, hΞ, hChosen, ?_⟩
  intro C₀ hC₀
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨R₀, C, PE, hR₀, hC, _hPE, hEstimate⟩ := actual_core_to_global_error_closed
    hN hΩ hb hg hJ hk₀ hk hσ hm hη hη1 hηm hρ hH hCg.le hCg.le hC₀ hK hinside hsep
  obtain ⟨PI, _hPI, hInner⟩ := actual_inner_closed_balls
    (hΩ := hΩ) (hb := hb) (hg := hg) (H := H) (Cg := Cg) (Cr := Cg) (m := m)
    hk₀ hk hρ hinside (zero_lt_one.trans hR₀)
  obtain ⟨PC, _hPC, hMember⟩ := actual_constructed_global_core_bound
    (hΩ := hΩ) (hb := hb) (hg := hg) (H := H) (Cg := Cg) (m := m) (η := η)
    (Ccorr := Ccorr) (Cforce := Cforce) (χ := χ)
    hk₀ hk hρ (zero_lt_one.trans hR₀) hinside
  refine ⟨R₀, hR₀, ?_⟩
  intro O₀ hO₀ hK₀ hK₀ball
  obtain ⟨PP, cstar, _hP₀P, _hPP, hcstar, hPolynomial⟩ := hPoly O₀ hO₀ hK₀ hK₀ball
  obtain ⟨c₀, PT, hc₀, _hPT, hBudget⟩ :=
    uniform_actual_core_accuracy_budget hk₀ hk hη hC hcstar hCc.le hC₀
  refine ⟨max P₀ (max PE (max PI (max PC (max PP PT)))), c₀, le_max_left _ _,
    hP₀.trans_le (le_max_left _ _), hc₀, ?_⟩
  intro p hp₀ hp κ t zstar
  have hpE : PE ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpI : PI ≤ p := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hpRest : max PC (max PP PT) ≤ p :=
    (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hpC : PC ≤ p := (le_max_left _ _).trans hpRest
  have hpP : PP ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hpRest)
  have hpT : PT ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hpRest)
  obtain ⟨hXO, hPositive, _hTube, hUnique, _hHalf⟩ := hPolynomial p hp₀ hpP κ
  have hBud := hBudget p κ hpT κ.property
  have hSelected := hMember p hpC (A p hp₀) κ (Ξ p hp₀ κ)
  refine ⟨hXO, hPositive, ?_, ?_⟩
  · refine ⟨Ξ p hp₀ κ, hXO, ?_, ?_⟩
    · exact hSelected.1.trans hBud.2.1
    · exact hSelected.2.trans hBud.2.2.1
  · intro z hz hTube
    obtain ⟨ξ₀, hξ₀, hrough, hcore⟩ := hTube
    obtain ⟨U, V, hrep, hU2, hV2, hUc, hVc, hU0, hV0, hpos, he⟩ := hz
    let d := (A p hp₀).d (κ, ξ₀)
    have hdpe : d.p = p := (A p hp₀).hdp (κ, ξ₀)
    have hdke : d.κ = (κ : ℝ) := (A p hp₀).hdk (κ, ξ₀)
    have hdxe : d.ξ = (ξ₀ : Fin N → E) := (A p hp₀).hdx (κ, ξ₀)
    have hEstimate' := hEstimate d (by simpa only [hdpe] using hpE) z U V hrep
      hU2 hV2 hUc hVc hU0 hV0 hpos (by simpa only [hdpe, hdke] using he)
      (by simpa only [hdpe] using hrough)
    have hballs : ∀ i, closedBall ((ξ₀ : Fin N → E) i)
        (R₀ * Real.exp (-(p * concentrationRate κ + (d.z i).1))) ⊆ closure Ω := by
      intro i
      have hi := (hInner d (by simpa only [hdpe] using hpI) i).trans subset_closure
      simpa only [hdpe, hdke, hdxe] using hi
    have hcEq := closed_core_error_eq_physical d z hrep hballs
    have hEst : ‖z.1 - d.closedU‖ + ‖z.2 - d.closedV‖ ≤
        C * (corePairNorm R₀
          (fun i => Real.exp (-(p * concentrationRate κ + (d.z i).1))) ξ₀
          (closedDatumExtension (z.1 - d.closedU))
          (closedDatumExtension (z.2 - d.closedV)) +
          (Real.exp (-(p * concentrationRate κ)))^η / p) := by
      rw [hcEq]
      simpa only [hdpe, hdke, hdxe] using hEstimate'
    have hSmall : ‖z.1 - d.closedU‖ + ‖z.2 - d.closedV‖ ≤ cstar / p^2 :=
      hBud.2.2.2 _ _ hcore hEst
    exact hUnique z ⟨U, V, hrep, hU2, hV2, hUc, hVc, hU0, hV0, hpos, he⟩
      ⟨ξ₀, hξ₀, hSmall⟩

/-- Original core-accuracy uniqueness, including constructed membership,
with the matching, shooting and decay parameters selected internally. -/
theorem original_core_accuracy_uniqueness {N : ℕ} [NeZero N] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) (hconn : IsPreconnected Ω)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {ξstar : Fin N → E} (ha : ξstar ∈ admissibleConfigurations N Ω)
    (L : (Fin N → E) ≃L[ℝ] (Fin N → E))
    (hHess : HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit : canonicalInteractionGradient hΩ hb hg ξstar = 0) :
    ∃ m η : ℝ, 2 < m ∧ 0 < η ∧ η < 1 ∧
      OriginalCoreAccuracySupply hΩ hb hg k₀ k₁ m η ξstar := by
  obtain ⟨m, l, u, σ, η, hJ, hm0, hm, hσ, hσ2, hη, hη1, hηm⟩ :=
    construction_parameter_selection hk₀ hk
  exact ⟨m, η, hm0, hη, hη1, original_core_accuracy_with_parameters hΩ hb hg hconn
    hJ hk₀ hk hm hσ hσ2 hη hη1 hηm ha L hHess hcrit⟩

end RadialPower.CoreAccuracy
