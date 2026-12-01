import CorrectionNeighborhoodFamilyC1
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperCorrectionConstructedFamilyC1
import CorrectionConfigurationThickening

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original compact configuration set need not have interior. A real
geometric thickening supplies a single actual correction family on a
neighbourhood, with the original cutoff kept fixed. Every original point
then has an ambient C1 neighbourhood for the same correction and multiplier.
The background radius is explicitly the smaller geometric radius. -/
theorem actual_neighborhood_correction_family_C1 {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ σ η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ → ℝ} (hχb : ∀ s, |χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1)
    (hone : ∀ s, 0 ≤ s → s ≤ ρ → χ s = 1)
    (hcut : ∀ s, 2*ρ ≤ s → χ s = 0) :
    let Kplus := cthickening (ρ/16) K
    let ρg := 15*ρ/16
    IsCompact Kplus ∧ K ⊆ interior Kplus ∧ 0 < ρg ∧
    ∃ H Cg P M C : ℝ, 0 ≤ H ∧ 0 < Cg ∧ 0 < P ∧ 0 < M ∧ 0 < C ∧
    ∀ p ≥ P,
    ∃ d : (Icc k₀ k₁ × Kplus) → ActualLinearBackground hΩ hb hgraph k₀ k₁ ρg H Cg Cg m Kplus,
      (∀ t, (d t).p = p) ∧ (∀ t, (d t).κ = t.1) ∧ (∀ t, (d t).ξ = t.2) ∧
      (∀ t, ‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
        (fun x y => canonicalGreen hΩ hb hgraph (x,y)) t.2‖ < 1) ∧
    ∃ z : (Icc k₀ k₁ × Kplus) → (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ),
    ∃ c : (Icc k₀ k₁ × Kplus) → (Fin N × Fin 2 → ℝ),
      Continuous z ∧ Continuous c ∧
      (∀ t, ‖z t‖ ≤ M*(Real.exp (-(p*concentrationRate t.1)))^η) ∧
      (∀ t, ∃ w : ActualNonlinearCorrection (d t) χ η C,
        w.φ = closedDatumExtension (z t).1 ∧ w.ψ = closedDatumExtension (z t).2 ∧ w.c = c t) ∧
      ∀ κ : Icc k₀ k₁,
      ∃ Z : (Fin N → E) → ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ),
        (∀ ξ : Kplus, Z ξ = (z (κ,ξ),c (κ,ξ))) ∧
        ContDiffOn ℝ 1 Z (interior Kplus) ∧ ∀ ξ ∈ K, ContDiffAt ℝ 1 Z ξ := by
  dsimp only
  obtain ⟨hKp,hKKp,hρg,hinsidep,hsepp⟩ := configuration_cthickening_geometry hK hρ hinside hsep
  have hsubp : cthickening (ρ/16) K ⊆ admissibleConfigurations N Ω := by
    intro ξ hξ
    constructor
    · intro i
      exact hinsidep ξ hξ i (mem_ball_self (by linarith))
    · intro i j hij heq
      have hi : ξ i ∈ ball (ξ i) (4*(15*ρ/16)) := mem_ball_self (by linarith)
      have hj : ξ i ∈ ball (ξ j) (4*(15*ρ/16)) := by simpa only [heq] using hi
      exact Set.disjoint_left.mp (hsepp ξ hξ i j hij) hi hj
  have honep : ∀ s, 0 ≤ s → s ≤ 15*ρ/16 → χ s = 1 := by
    intro s hs hsr
    exact hone s hs (by linarith)
  have hcutp : ∀ s, 3*(15*ρ/16) ≤ s → χ s = 0 := by
    intro s hs
    exact hcut s (by linarith)
  obtain ⟨H,Cg,P,M,C,hH,hCg,hP,hM,hC,hfamily⟩ := constructed_nonlinear_family_contDiffOn
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρg hKp hsubp hinsidep hsepp hσ hσ2 hη hη1 hηm
    hχb hχ hnear honep hcutp
  refine ⟨hKp,hKKp,hρg,H,Cg,P,M,C,hH,hCg,hP,hM,hC,?_⟩
  intro p hp
  obtain ⟨d,hdp,hdk,hdx,htube,z,c,hz,hc,hsmall,hw,hc1⟩ := hfamily p hp
  refine ⟨d,hdp,hdk,hdx,htube,z,c,hz,hc,hsmall,hw,?_⟩
  intro κ
  obtain ⟨Z,hZ,hZc⟩ := hc1 κ
  exact ⟨Z,hZ,hZc,fun ξ hξ => (hZc ξ (hKKp hξ)).contDiffAt (isOpen_interior.mem_nhds (hKKp hξ))⟩

end PlanarArxiv.Construction
