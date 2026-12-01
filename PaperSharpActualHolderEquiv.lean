import PaperSharpHolderAugmentedEquiv
import PaperSharpActualHolderCoefficients
import PaperSharpActualHolderInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction NNReal
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.SharpInverse RadialPower.SharpSchauder
open BoundaryGeometry BoundaryGeometry.HolderGeometry
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
open SharpSchauder DifferentialGeometry.Analysis.Schauder ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original augmented sharp operator at the same actual nonlinear
correction is a continuous linear isomorphism on the entire classical
zero-boundary C2,alpha space. Its inverse and norm estimates are derived
internally from the original projected system. -/
theorem actual_sharp_prescribed_holder_equiv {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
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
      ∀ {C₀ : ℝ} (a : ActualNonlinearCorrection d χ η C₀),
      EqOn (closedDatumExtension z.1) a.φ (closure Ω) →
      EqOn (closedDatumExtension z.2) a.ψ (closure Ω) →
      2 < d.p → 2 < d.κ*d.p → ∀ {α : ℝ≥0} (hα : 0 < α), α < 1 → α ≤ α₀ →
      ∃ aH bH : BoundedHolderSpace (X := closure Ω) (F := ℝ) α,
      ∃ qH : (Fin N × Fin 2) → BoundedHolderSpace (X := closure Ω) (F := ℝ) α,
      (∀ x : closure Ω, aH x = d.sharpPotentialU z x) ∧
      (∀ x : closure Ω, bH x = d.sharpPotentialV z x) ∧
      (∀ j (x : closure Ω), qH j x = d.testingWeight χ j x) ∧
      ∃ e : AugmentedC2ZeroHolder Ω α (finite_C2_uniqueDiffOn_closure hΩ hgraph)
          (Fin N × Fin 2) ≃L[ℝ] AugmentedHolderData Ω α (Fin N × Fin 2),
        ∀ t, e t = holderAugmentedForward hΩ hb (finite_C2_uniqueDiffOn_closure hΩ hgraph)
          hα aH bH qH t := by
  obtain ⟨P,hP,hInv⟩ := actual_sharp_prescribed_holder_inverse hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk
    hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hM hχb hχ hnear hone hcut
  refine ⟨P,hP,?_⟩
  intro d hd z hz C₀ a hzφ hzψ hp hq α hα hα1 hle
  obtain ⟨S,hS,A,B,hA,hB,hAB⟩ := hInv d hd z hz a hzφ hzψ hp hq hα hα1 hle
  obtain ⟨aH,bH,qH,haH,hbH,hqH⟩ := actual_sharp_holder_coefficients d a z hzφ hzψ hp hq
    (hχ.of_le (by norm_num)) hnear hα hα1
  let T := S.comp (augmentedHolderInclusion (ι := Fin N × Fin 2) hα)
  have hea : EqOn (d.sharpPotentialU z)
      (closedDatumExtension (holderToBoundedContinuous hα aH)) (closure Ω) := by
    intro x hx
    rw [closedDatumExtension_apply _ x hx, holderToBoundedContinuous_apply]
    exact (haH ⟨x,hx⟩).symm
  have heb : EqOn (d.sharpPotentialV z)
      (closedDatumExtension (holderToBoundedContinuous hα bH)) (closure Ω) := by
    intro x hx
    rw [closedDatumExtension_apply _ x hx, holderToBoundedContinuous_apply]
    exact (hbH ⟨x,hx⟩).symm
  have heq (j : Fin N × Fin 2) : EqOn (d.testingWeight χ j)
      (closedDatumExtension (holderToBoundedContinuous hα (qH j))) (closure Ω) := by
    intro x hx
    rw [closedDatumExtension_apply _ x hx, holderToBoundedContinuous_apply]
    exact (hqH j ⟨x,hx⟩).symm
  have hT (h : AugmentedHolderData Ω α (Fin N × Fin 2)) :
      ClosedHolderCoupledSolution hα aH bH qH h
        (closedDatumExtension (T h).1.1) (closedDatumExtension (T h).1.2) (T h).2 := by
    exact ((hS (augmentedHolderInclusion hα h)).1).congr_closed hΩ hea heb heq
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hUnique (h : AugmentedHolderData Ω α (Fin N × Fin 2)) (u v : E → ℝ)
      (c : Fin N × Fin 2 → ℝ) (hs : ClosedHolderCoupledSolution hα aH bH qH h u v c) :
      EqOn u (closedDatumExtension (T h).1.1) (closure Ω) ∧
      EqOn v (closedDatumExtension (T h).1.2) (closure Ω) ∧ c = (T h).2 := by
    apply (hS (augmentedHolderInclusion hα h)).2 u v c
    exact hs.congr_closed hΩ hea.symm heb.symm (fun j => (heq j).symm)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hzero (h : AugmentedHolderData Ω α (Fin N × Fin 2)) :
      EqOn (closedDatumExtension (T h).1.1) (fun _ => 0) (frontier Ω) ∧
      EqOn (closedDatumExtension (T h).1.2) (fun _ => 0) (frontier Ω) := by
    have hh := d.sharpSolution_regularity z (hχ.of_le (by norm_num)) hnear
      (closedDatumExtension (augmentedHolderInclusion hα h).1.1).continuous.continuousOn
      (closedDatumExtension (augmentedHolderInclusion hα h).1.2).continuous.continuousOn
      (hS (augmentedHolderInclusion hα h)).1
    exact ⟨hh.2.2.2.2.1,hh.2.2.2.2.2.1⟩
  obtain ⟨e,he⟩ := holder_augmented_equiv_of_solution_operator hΩ hb hgraph
    (finite_C2_uniqueDiffOn_closure hΩ hgraph) hα hα1 aH bH qH T hT hUnique hA.le hB.le
    (fun h => (hAB h).1) (fun h => (hAB h).2) (fun h => (hzero h).1) (fun h => (hzero h).2)
  exact ⟨aH,bH,qH,haH,hbH,hqH,e,he⟩

end PlanarArxiv.Construction
