import SharpActualPrescribedOperator
import PaperNonlinearActualSecondBound
import PaperNonlinearClosedBackground
import SharpPrescribedClosedOperator
import PaperSharpActualPrescribedSolution

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.SharpInverse
open scoped NNReal
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual prescribed-moment inverse is a bounded linear map on closed
continuous data, including the same multipliers and every prescribed moment.
This statement precedes the stronger Holder norm upgrade. -/
theorem actual_sharp_prescribed_moment_operator {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l t ρ H Cg Cr σ η M : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l t) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η < m-2) (hM : 0 < M)
    {χ : ℝ → ℝ} (hχb : ∀ s, |χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1) (hone : ∀ s, 0 ≤ s → s ≤ ρ → χ s = 1)
    (hcut : ∀ s, 3*ρ ≤ s → χ s = 0) :
    ∃ P : ℝ, 0 < P ∧
      ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K, P ≤ d.p →
      ∀ z : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ),
      ‖z‖ ≤ M*(Real.exp (-(d.p*concentrationRate d.κ)))^η →
      ∃ S : (((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ)) →L[ℝ]
        (((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ)),
      ∀ h, d.SharpSolution z χ (closedDatumExtension h.1.1) (closedDatumExtension h.1.2)
        (closedDatumExtension (S h).1.1) (closedDatumExtension (S h).1.2) (S h).2 h.2 ∧
        ∀ u v c, d.SharpSolution z χ (closedDatumExtension h.1.1) (closedDatumExtension h.1.2)
          u v c h.2 → EqOn u (closedDatumExtension (S h).1.1) (closure Ω) ∧
          EqOn v (closedDatumExtension (S h).1.2) (closure Ω) ∧ c = (S h).2 := by
  classical
  obtain ⟨P₀, _, hP₀, _, hZero⟩ := actual_sharp_zero_moment_inverse hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk
    hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hM hχb hχ hnear hcut
  obtain ⟨P₁, _, _, _, hAll⟩ := actual_sharp_prescribed_moment_solution hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk
    hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hM hχb hχ hnear hone hcut
  refine ⟨max P₀ P₁, hP₀.trans_le (le_max_left _ _), ?_⟩
  intro d hd z hz
  obtain ⟨U, J, hInv⟩ := hZero d ((le_max_left _ _).trans hd) z hz
  have hJsol (f : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) :
      d.SharpSolution z χ (closedDatumExtension f.1) (closedDatumExtension f.2)
        (closedDatumExtension (J f).1.1) (closedDatumExtension (J f).1.2) (J f).2 0 := by
    obtain ⟨he, hs, _⟩ := hInv f
    rw [he]
    exact (d.sharpSolution_zero_iff_closed_base z f (U f) χ (J f).2).mpr hs
  have hBasis (j : Fin N × Fin 2) :
      ∃ V : ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ),
        d.SharpSolution z χ (fun _ => 0) (fun _ => 0)
          (closedDatumExtension V.1.1) (closedDatumExtension V.1.2) V.2 (Pi.single j 1) := by
    obtain ⟨u, v, c, hs, _⟩ := hAll d ((le_max_right _ _).trans hd) z hz
      (fun _ => 0) (fun _ => 0) continuousOn_const continuousOn_const (Pi.single j 1)
    refine ⟨((closedContinuousDatum hb u hs.hu, closedContinuousDatum hb v hs.hv), c), ?_⟩
    exact hs.congr hΩ (fun _ _ => rfl) (fun _ _ => rfl)
      (closedDatumExtension_datum_eqOn hb u hs.hu).symm
      (closedDatumExtension_datum_eqOn hb v hs.hv).symm
  choose V hV using hBasis
  have hQ : ∀ i, ContinuousOn (d.testingWeight χ i) (closure Ω) := fun i =>
    (translationTestingWeight_continuous hχ.continuous _ _ _).continuousOn
  obtain ⟨S, hS⟩ := prescribed_closed_operator_of_zero_and_basis hΩ hb
    (d.sharpPotentialU z) (d.sharpPotentialV z) (d.testingWeight χ) hQ J hJsol V hV
  refine ⟨S, ?_⟩
  intro h
  refine ⟨hS h, ?_⟩
  obtain ⟨u₀, v₀, c₀, _, _, _, _, _, _, _, _, _, _, hUnique⟩ :=
    hAll d ((le_max_right _ _).trans hd) z hz
      (closedDatumExtension h.1.1) (closedDatumExtension h.1.2)
      (closedDatumExtension h.1.1).continuous.continuousOn
      (closedDatumExtension h.1.2).continuous.continuousOn h.2
  obtain ⟨hSu, hSv, hSc⟩ := hUnique _ _ _ (hS h)
  intro u v c hs
  obtain ⟨hu, hv, hc⟩ := hUnique u v c hs
  exact ⟨hu.trans hSu.symm, hv.trans hSv.symm, hc.trans hSc.symm⟩

end PlanarArxiv.Construction
