import CoreGlobalActualMeanValue
import CoreGlobalResidualSource
import CoreGlobalSupNorm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Metric
open scoped Topology BigOperators BoundedContinuousFunction
namespace RadialPower.CoreGlobal
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  Residual ProjectionCell ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
  LinearBarrier
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual core-to-global estimate. Every coefficient, residual bound,
inner-ball inclusion and barrier inequality is internally supplied for the
same matching background. The rough bound and conclusion use the original
sum of the two suprema. -/
theorem actual_core_to_global_error {N : ℕ} (hN : 0 < N) {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u σ η ρ H Cg Cr C₀ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hσ : 0 < σ) (hm : 2 + σ < m) (hη : 0 < η) (hη1 : η < 1)
    (hηm : η ≤ m - 2 - σ) (hρ : 0 < ρ) (hH : 0 ≤ H)
    (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr) (hC₀ : 0 < C₀)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4 * ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i ≠ j →
      Disjoint (ball (ξ i) (4 * ρ)) (ball (ξ j) (4 * ρ))) :
    ∃ R₀ C P : ℝ, 1 < R₀ ∧ 0 < C ∧ 0 < P ∧
      ∀ d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K, P ≤ d.p →
      ∀ U V : E → ℝ,
      ContDiffOn ℝ 2 U Ω → ContDiffOn ℝ 2 V Ω →
      ContinuousOn U (closure Ω) → ContinuousOn V (closure Ω) →
      EqOn U (fun _ => 0) (frontier Ω) → EqOn V (fun _ => 0) (frontier Ω) →
      (∀ x ∈ Ω, 0 < U x ∧ 0 < V x) →
      (∀ x ∈ Ω, -Laplacian.laplacian U x = (V x)^d.p ∧
        -Laplacian.laplacian V x = (U x)^(d.κ * d.p)) →
      starGauge Ω (fun _ => 1) (fun x => U x - d.sumU x) +
        starGauge Ω (fun _ => 1) (fun x => V x - d.sumV x) ≤ C₀ / d.p →
      starGauge Ω (fun _ => 1) (fun x => U x - d.sumU x) +
        starGauge Ω (fun _ => 1) (fun x => V x - d.sumV x) ≤
      C * (corePairNorm R₀
        (fun i => Real.exp (-(d.p * concentrationRate d.κ + (d.z i).1))) d.ξ
        (fun x => U x - d.sumU x) (fun x => V x - d.sumV x) +
        (Real.exp (-(d.p * concentrationRate d.κ)))^η / d.p) := by
  have hm2 : 2 < m := by linarith
  obtain ⟨PM, A, _hPM, hA, hMV⟩ := actual_mean_value_potential_tail
    hΩ hb hg hJ hk₀ hk hm2 hρ hH hCg hCr hC₀.le hK hinside
  obtain ⟨R, C, PB, hR, hC, hPB, hcmp⟩ :=
    uniform_core_global_norm hΩ hb hg N hN hσ hm hA.le
  obtain ⟨PR, CR, _hPR, hCR, hsource⟩ := actual_residual_pointwise_bound
    hΩ hb hg hJ hk₀ hk hm2 hσ.le hη hη1 hηm hρ hH hCg hCr hK hinside hsep
  obtain ⟨PI, _hPI, hball⟩ := actual_inner_closed_balls
    (hΩ := hΩ) (hb := hb) (hg := hg) (H := H) (Cg := Cg) (Cr := Cr) (m := m)
    hk₀ hk hρ hinside (zero_lt_one.trans hR)
  refine ⟨R, C * max 1 CR, max PB (max PM (max PR PI)), hR,
    mul_pos hC (zero_lt_one.trans_le (le_max_left _ _)),
    hPB.trans_le (le_max_left _ _), ?_⟩
  intro d hd U V hU2 hV2 hUc hVc hU0 hV0 hpos he hrough
  have hpB : PB ≤ d.p := (le_max_left _ _).trans hd
  have hpM : PM ≤ d.p := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hpR : PR ≤ d.p := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hd))
  have hpI : PI ≤ d.p := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hd))
  obtain ⟨hφc, hψc, hφ2, hψ2, hz, _, _, hab, hEq⟩ :=
    actual_error_mean_value_equations d hU2 hV2 hUc hVc hU0 hV0 hpos he
  have hpoint : ∀ x ∈ Ω, |U x - d.sumU x| + |V x - d.sumV x| ≤ C₀ / d.p :=
    fun _ hx => (pair_abs_le_sum_sup hb hφc hψc hx).trans hrough
  let δ (i : Fin N) := Real.exp (-(d.p * concentrationRate d.κ + (d.z i).1))
  have hδ : ∀ i, 0 < δ i := fun _ => Real.exp_pos _
  have hballs : ∀ i, closedBall (d.ξ i) (R * δ i) ⊆ closure Ω :=
    fun i => (hball d hpI i).trans subset_closure
  let e := (Real.exp (-(d.p * concentrationRate d.κ)))^η / d.p
  have he0 : 0 ≤ e := div_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)
    (zero_lt_one.trans d.hp).le
  have hs : ∀ x ∈ Ω, |(-d.residualU x)| + |(-d.residualV x)| ≤
      (CR * e) * residualWeight σ δ d.ξ x := by
    intro x hx
    simpa only [abs_neg, e, mul_div_assoc] using hsource d hpR x hx
  have hh := hcmp d.p hpB δ d.ξ hδ hballs
    (fun x => U x - d.sumU x) (fun x => V x - d.sumV x)
    (candidatePotentialU d V) (candidatePotentialV d U)
    (roughExteriorRemainder d.p ρ d.ξ) (fun x => -d.residualU x) (fun x => -d.residualV x)
    hφc hψc hφ2 hψ2 hz (fun x _ => (hab x).1) (fun x _ => (hab x).2)
    (hMV d hpM U V hpoint)
    (fun x _ => (roughExteriorRemainder_bounds (zero_lt_one.trans d.hp) ρ d.ξ x).2)
    (fun x hx => by simpa only [sub_eq_add_neg] using (hEq x hx).1)
    (fun x hx => by simpa only [sub_eq_add_neg] using (hEq x hx).2)
    (CR * e) (mul_nonneg hCR.le he0) hs
  have hcore := (corePairNorm_bounds hN (zero_lt_one.trans hR) hδ d.ξ hφc hψc hballs).1
  have hbgt : corePairNorm R δ d.ξ (fun x => U x - d.sumU x)
      (fun x => V x - d.sumV x) + CR * e ≤
      max 1 CR * (corePairNorm R δ d.ξ (fun x => U x - d.sumU x)
        (fun x => V x - d.sumV x) + e) := by
    calc
      _ ≤ max 1 CR * corePairNorm R δ d.ξ (fun x => U x - d.sumU x)
          (fun x => V x - d.sumV x) + max 1 CR * e :=
        add_le_add (by nlinarith [le_max_left (1 : ℝ) CR])
          (mul_le_mul_of_nonneg_right (le_max_right _ _) he0)
      _ = _ := by ring
  exact hh.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbgt hC.le)

/-- The same estimate in the original sum norm of the closed representatives.
The pointwise representatives are the given classical pair, not a replacement
solution or a differently chosen matching background. -/
theorem actual_core_to_global_error_closed {N : ℕ} (hN : 0 < N) {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u σ η ρ H Cg Cr C₀ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hσ : 0 < σ) (hm : 2 + σ < m) (hη : 0 < η) (hη1 : η < 1)
    (hηm : η ≤ m - 2 - σ) (hρ : 0 < ρ) (hH : 0 ≤ H)
    (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr) (hC₀ : 0 < C₀)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4 * ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i ≠ j →
      Disjoint (ball (ξ i) (4 * ρ)) (ball (ξ j) (4 * ρ))) :
    ∃ R₀ C P : ℝ, 1 < R₀ ∧ 0 < C ∧ 0 < P ∧
      ∀ d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K, P ≤ d.p →
      ∀ (z : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) (U V : E → ℝ),
      (∀ x : closure Ω, z.1 x = U x ∧ z.2 x = V x) →
      ContDiffOn ℝ 2 U Ω → ContDiffOn ℝ 2 V Ω →
      ContinuousOn U (closure Ω) → ContinuousOn V (closure Ω) →
      EqOn U (fun _ => 0) (frontier Ω) → EqOn V (fun _ => 0) (frontier Ω) →
      (∀ x ∈ Ω, 0 < U x ∧ 0 < V x) →
      (∀ x ∈ Ω, -Laplacian.laplacian U x = (V x)^d.p ∧
        -Laplacian.laplacian V x = (U x)^(d.κ * d.p)) →
      ‖z.1 - d.closedU‖ + ‖z.2 - d.closedV‖ ≤ C₀ / d.p →
      ‖z.1 - d.closedU‖ + ‖z.2 - d.closedV‖ ≤
      C * (corePairNorm R₀
        (fun i => Real.exp (-(d.p * concentrationRate d.κ + (d.z i).1))) d.ξ
        (fun x => U x - d.sumU x) (fun x => V x - d.sumV x) +
        (Real.exp (-(d.p * concentrationRate d.κ)))^η / d.p) := by
  obtain ⟨R, C, P, hR, hC, hP, h⟩ := actual_core_to_global_error
    hN hΩ hb hg hJ hk₀ hk hσ hm hη hη1 hηm hρ hH hCg hCr hC₀ hK hinside hsep
  refine ⟨R, C, P, hR, hC, hP, ?_⟩
  intro d hd z U V hrep hU2 hV2 hUc hVc hU0 hV0 hpos he hrough
  have hgu : starGauge Ω (fun _ => 1) (fun x => U x - d.sumU x) =
      ‖z.1 - d.closedU‖ := by
    rw [← closedDatum_starGauge_one hb (z.1 - d.closedU)]
    apply starGauge_eq_of_eqOn
    intro x hx
    simp only [closedDatumExtension_apply _ x (subset_closure hx),
      BoundedContinuousFunction.sub_apply, ActualLinearBackground.closedU,
      closedContinuousDatum_apply, (hrep ⟨x, subset_closure hx⟩).1]
  have hgv : starGauge Ω (fun _ => 1) (fun x => V x - d.sumV x) =
      ‖z.2 - d.closedV‖ := by
    rw [← closedDatum_starGauge_one hb (z.2 - d.closedV)]
    apply starGauge_eq_of_eqOn
    intro x hx
    simp only [closedDatumExtension_apply _ x (subset_closure hx),
      BoundedContinuousFunction.sub_apply, ActualLinearBackground.closedV,
      closedContinuousDatum_apply, (hrep ⟨x, subset_closure hx⟩).2]
  have hh := h d hd U V hU2 hV2 hUc hVc hU0 hV0 hpos he
    (by simpa only [hgu, hgv] using hrough)
  simpa only [hgu, hgv] using hh

end RadialPower.CoreGlobal
