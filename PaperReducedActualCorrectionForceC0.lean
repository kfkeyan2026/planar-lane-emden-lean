import ReducedActualCorrectionForceC0
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedActualForceLimit
import PaperReducedActualCorrectionExteriorSupply
import ReducedForceLocalCongruence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction

open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction

open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell
  Matching Geometric MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_correction_force_C0 {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η Ccorr : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 + σ < m) (hρ : 0 < ρ)
    (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4 * ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i ≠ j →
      Disjoint (ball (ξ i) (4 * ρ)) (ball (ξ j) (4 * ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2)
    (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m - 2 - σ)
    {χ : ℝ → ℝ} (hχb : ∀ s, |χ s| ≤ 1)
    (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1)
    (hCcorr : 0 < Ccorr) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧
      ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
        P ≤ d.p →
        ∀ a : ActualNonlinearCorrection d χ η Ccorr,
          ∀ i : Fin N,
            ‖(d.p ^ 2 /
                (canonicalOuterCoefficientU d.κ *
                  canonicalOuterCoefficientV d.κ)) •
                nonlinearForce d.p (d.κ * d.p)
                  (fun y => d.sumU y + a.φ y)
                  (fun y => d.sumV y + a.ψ y)
                  (d.ξ i) (3 * ρ) -
              canonicalInteractionGradient hΩ hb hgraph d.ξ i‖ ≤
              C * Real.log d.p / d.p := by
  obtain ⟨P, C, hP, hC, hlimit⟩ :=
    actual_nonlinear_force_reduced_limit
      (M := Ccorr) (Cc := Ccorr)
      hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr
      hK hinside hsep hσ hσ2 hη hη1 hηm
      hχb hχ hnear hCcorr hCcorr.le
  refine ⟨P, C, hP, hC, ?_⟩
  intro d hd a i
  have hbound :=
    hlimit d hd a.closedPair a.c
      a.closedPair_solution a.closedPair_norm a.multiplierSmall i
  obtain ⟨heU, heV⟩ := a.closedPair_eq
  have hu :
      EqOn
        (fun y => d.sumU y + closedDatumExtension a.closedPair.1 y)
        (fun y => d.sumU y + a.φ y) Ω := by
    intro y hy
    dsimp only
    rw [heU (subset_closure hy)]
  have hv :
      EqOn
        (fun y => d.sumV y + closedDatumExtension a.closedPair.2 y)
        (fun y => d.sumV y + a.ψ y) Ω := by
    intro y hy
    dsimp only
    rw [heV (subset_closure hy)]
  have hcircle :
      ∀ θ : ℝ, d.ξ i + (3 * ρ) • circleNormal θ ∈ Ω := by
    intro θ
    apply hinside d.ξ d.hξ i
    have hn : ‖circleNormal θ‖ = 1 := by
      exact circleNormal_norm θ
    apply mem_ball.mpr
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 3 * ρ),
      hn, mul_one]
    linarith
  have hforce :=
    nonlinearForce_congr_on_open hΩ
      (p := d.p) (q := d.κ * d.p)
      (ξ := d.ξ i) (R := 3 * ρ) hu hv hcircle
  rw [hforce] at hbound
  exact hbound

end PlanarArxiv.Construction
