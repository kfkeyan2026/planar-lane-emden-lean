import CorrectionExteriorSharpPotential
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperConstructionCorrectedExteriorValues
import PaperSharpActualPotentialDifference

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option warningAsError true

noncomputable section

open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction

open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction

open LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge NonlinearFixedPoint

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_sharp_potentials_bounded_exterior {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc r : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hρ : 0 < ρ) (hH : 0 ≤ H)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4 * ρ) ⊆ Ω)
    (hσ : 0 ≤ σ) (hσ2 : σ ≤ 2) (hη : 0 < η)
    {χ : ℝ → ℝ} (hχb : ∀ s, |χ s| ≤ 1)
    (hM : 0 < M) (hCc : 0 ≤ Cc) (hr : 0 < r) :
    ∃ P : ℝ, 0 < P ∧
      ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
        P ≤ d.p →
        ∀ z : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ),
        ∀ c : Fin N × Fin 2 → ℝ,
        let a := (Real.exp (-(d.p * concentrationRate d.κ))) ^ η
        ‖z‖ ≤ M * a →
        (∑ j, |c j|) ≤ Cc * a / d.p →
        ∀ x ∈ closure Ω, (∀ i, r ≤ ‖x - d.ξ i‖) →
        |d.sharpPotentialU z x| + |d.sharpPotentialV z x| ≤ 1 := by
  obtain ⟨P₀, C, hP₀, hC, hsource⟩ :=
    actual_corrected_exterior_value_source_bound hΩ hb hgraph hholder hα₀ hα₀1
      hJ hk₀ hk hm hρ hH hK hinside hσ hσ2 hη hχb hM hCc hr
  obtain ⟨P₁, hP₁, hjets⟩ :=
    uniform_small_power_two_jets (C := C) (C₀ := 0)
      (k₀ := k₀) (k₁ := k₁) (M := 0)
      hC.le (by norm_num) hk₀ (by norm_num)
  refine ⟨max P₀ P₁, hP₀.trans_le (le_max_left _ _), ?_⟩
  intro d hP z c
  dsimp only
  intro hz hc x hx hfar
  have hp₀ : P₀ ≤ d.p := (le_max_left _ _).trans hP
  have hp₁ : P₁ ≤ d.p := (le_max_right _ _).trans hP
  let U : ℝ := d.sumU x + closedDatumExtension z.1 x
  let V : ℝ := d.sumV x + closedDatumExtension z.2 x
  let Q : ℝ := ∑ j, c j * d.testingWeight χ j x
  have hs := hsource d hp₀ z c hz hc x hx hfar
  change |U| + |V| + |(max V 0) ^ d.p + Q| +
    |(max U 0) ^ (d.κ * d.p) + Q| ≤ C / d.p at hs
  have hvalues : |U| + |V| ≤ C / d.p := by
    linarith only [hs,
      abs_nonneg ((max V 0) ^ d.p + Q),
      abs_nonneg ((max U 0) ^ (d.κ * d.p) + Q)]
  have hzero : |(0 : ℝ)| ≤ (0 : ℝ) / d.p := by
    simp only [abs_zero, zero_div, le_refl]
  have hjet := (hjets d.p d.κ hp₁ d.hκ).2.2
    U V 0 0 hvalues hzero hzero
  simp only [add_zero] at hjet
  have hexp : Real.exp (-(0 : ℝ) * d.p) = 1 := by
    rw [neg_zero, zero_mul, Real.exp_zero]
  rw [hexp] at hjet
  have hderivs :
      |deriv (fun t : ℝ => (max t 0) ^ d.p) V| +
        |deriv (fun t : ℝ => (max t 0) ^ (d.κ * d.p)) U| ≤ 1 := by
    linarith only [hjet,
      abs_nonneg ((max V 0) ^ d.p),
      abs_nonneg ((max U 0) ^ (d.κ * d.p)),
      abs_nonneg (deriv (deriv (fun t : ℝ => (max t 0) ^ d.p)) V),
      abs_nonneg
        (deriv (deriv (fun t : ℝ => (max t 0) ^ (d.κ * d.p))) U)]
  rw [Residual.deriv_positive_part_power
      (by linarith [d.hp] : 1 < d.p),
    Residual.deriv_positive_part_power
      (by linarith [d.hq] : 1 < d.κ * d.p)] at hderivs
  convert hderivs using 1
  rfl

end PlanarArxiv.Construction
