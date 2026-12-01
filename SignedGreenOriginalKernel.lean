import SignedGreenOriginalDomainMeasure
import SignedGreenOperatorKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.SignedGreen
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The compact-kernel argument applied to the original Lebesgue integrals,
with no change of source or added boundary measure. -/
theorem original_localized_green_uniform {Ω K : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (hKc : IsCompact K) (hK : K ⊆ closure Ω)
    (χ : Plane → ℝ) (hχ : Continuous χ)
    (hχΩ : tsupport χ ⊆ Ω) (hsep : Disjoint K (tsupport χ))
    (f : ℕ → Plane → ℝ) (hf : ∀ n, IntegrableOn (f n) Ω)
    {C : ℝ} (hC : 0 ≤ C) (hmass : ∀ n, (∫ y in Ω, |f n y|) ≤ C)
    (hweak : ∀ ψ : Plane → ℝ, ContinuousOn ψ (closure Ω) →
      Tendsto (fun n => ∫ y in Ω, ψ y*f n y) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ K,
      |∫ y in Ω, (χ y * canonicalGreen hΩ hΩb hgraph (x,y)) * f n y| < ε := by
  have hf' (n : ℕ) := (closedDomain_integrable_iff Ω (f n)).mpr (hf n)
  have hm' (n : ℕ) :
      (∫ y : closure Ω, |f n y| ∂closedDomainMeasure Ω) ≤ C := by
    rw [closedDomain_integral Ω (fun y => |f n y|)]
    exact hmass n
  intro ε hε
  have hu := localized_canonicalGreen_integrals_uniform hΩ hΩb hgraph hKc hK χ hχ hχΩ hsep
    (closedDomainMeasure Ω) (fun n y => f n y) hf' hC hm' (closedDomain_weak_tests f hweak) ε hε
  filter_upwards [hu] with n hn
  intro x hx
  have hh := hn ⟨x,hx⟩
  rw [closedDomain_integral Ω (fun y => (χ y * canonicalGreen hΩ hΩb hgraph (x,y))*f n y)] at hh
  exact hh

theorem original_localized_green_direction_uniform {Ω K : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (hKc : IsCompact K) (hK : K ⊆ closure Ω)
    (χ : Plane → ℝ) (hχ : Continuous χ)
    (hχΩ : tsupport χ ⊆ Ω) (hsep : Disjoint K (tsupport χ))
    (f : ℕ → Plane → ℝ) (hf : ∀ n, IntegrableOn (f n) Ω)
    {C : ℝ} (hC : 0 ≤ C) (hmass : ∀ n, (∫ y in Ω, |f n y|) ≤ C)
    (hweak : ∀ ψ : Plane → ℝ, ContinuousOn ψ (closure Ω) →
      Tendsto (fun n => ∫ y in Ω, ψ y*f n y) atTop (𝓝 0))
    (v : Plane) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ K,
      |∫ y in Ω, (χ y * canonicalSpatialDerivative hΩ hΩb hgraph (x,y) v) * f n y| < ε := by
  have hf' (n : ℕ) := (closedDomain_integrable_iff Ω (f n)).mpr (hf n)
  have hm' (n : ℕ) :
      (∫ y : closure Ω, |f n y| ∂closedDomainMeasure Ω) ≤ C := by
    rw [closedDomain_integral Ω (fun y => |f n y|)]
    exact hmass n
  intro ε hε
  have hu := localized_canonicalDerivative_integrals_uniform hΩ hΩb hgraph hKc hK χ hχ hχΩ hsep
    (closedDomainMeasure Ω) (fun n y => f n y) hf' hC hm' (closedDomain_weak_tests f hweak) v ε hε
  filter_upwards [hu] with n hn
  intro x hx
  have hh := hn ⟨x,hx⟩
  rw [closedDomain_integral Ω (fun y => (χ y * canonicalSpatialDerivative hΩ hΩb hgraph (x,y) v)*f n y)] at hh
  exact hh

theorem closedDomain_operator_integral (Ω : Set Plane) (g : Plane → Plane →L[ℝ] ℝ) :
    (∫ y : closure Ω, g y ∂closedDomainMeasure Ω) = ∫ y in Ω, g y := by
  rw [closedDomainMeasure,integral_subtype_comap isClosed_closure.measurableSet]
  rw [Measure.restrict_restrict isClosed_closure.measurableSet,
    inter_eq_right.mpr subset_closure]

/-- The actual derivative-kernel integrals converge in operator norm,
uniformly over the original compact set, including boundary points. -/
theorem original_localized_green_operator_uniform {Ω K : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (hKc : IsCompact K) (hK : K ⊆ closure Ω)
    (χ : Plane → ℝ) (hχ : Continuous χ)
    (hχΩ : tsupport χ ⊆ Ω) (hsep : Disjoint K (tsupport χ))
    (f : ℕ → Plane → ℝ) (hf : ∀ n, IntegrableOn (f n) Ω)
    {C : ℝ} (hC : 0 ≤ C) (hmass : ∀ n, (∫ y in Ω, |f n y|) ≤ C)
    (hweak : ∀ ψ : Plane → ℝ, ContinuousOn ψ (closure Ω) →
      Tendsto (fun n => ∫ y in Ω, ψ y*f n y) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ K,
      ‖∫ y in Ω, f n y • (χ y • canonicalSpatialDerivative hΩ hΩb hgraph (x,y))‖ < ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩb.isCompact_closure
  have hf' (n : ℕ) := (closedDomain_integrable_iff Ω (f n)).mpr (hf n)
  have hm' (n : ℕ) :
      (∫ y : closure Ω, |f n y| ∂closedDomainMeasure Ω) ≤ C := by
    rw [closedDomain_integral Ω (fun y => |f n y|)]
    exact hmass n
  intro ε hε
  have hu := signed_operator_kernel_integrals_uniform (closedDomainMeasure Ω)
    (fun n y => f n y) hf' hC hm' (closedDomain_weak_tests f hweak) _
    (localized_canonicalDerivative_continuous hΩ hΩb hgraph hK χ hχ hχΩ hsep) ε hε
  filter_upwards [hu] with n hn
  intro x hx
  have hh := hn ⟨x,hx⟩
  rw [closedDomain_operator_integral Ω
    (fun y => f n y • (χ y • canonicalSpatialDerivative hΩ hΩb hgraph (x,y)))] at hh
  exact hh

end RadialPower.SignedGreen
