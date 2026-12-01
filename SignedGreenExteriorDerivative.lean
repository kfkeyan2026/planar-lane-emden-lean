import SignedGreenLocalizedDerivative
import SignedGreenDomainChart

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.SignedGreen
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual original-domain integral can be differentiated within the
original closure at every point outside the cutoff support. The coordinate
patch is constructed from the real domain geometry, not supplied. -/
theorem original_localized_green_hasFDerivWithinAt {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (χ : Plane → ℝ) (hχ : Continuous χ) (hχΩ : tsupport χ ⊆ Ω)
    {f : Plane → ℝ} (hf : IntegrableOn f Ω)
    {x : Plane} (hx : x ∈ closure Ω) (hsep : x ∉ tsupport χ) :
    HasFDerivWithinAt (fun z => ∫ y in Ω, (χ y * canonicalGreen hΩ hΩb hgraph (z,y))*f y)
      (∫ y in Ω, f y • (χ y • canonicalSpatialDerivative hΩ hΩb hgraph (x,y))) (closure Ω) x := by
  obtain ⟨T,S,hT,hTi,hSc,hS,_hu,hpoint,hsub,hnhds⟩ :=
    closed_domain_compact_convex_chart hΩ hgraph hx (isClosed_tsupport χ).isOpen_compl hsep
  have hdis : Disjoint (T '' S) (tsupport χ) :=
    disjoint_left.mpr (fun z hz hzs => (hsub hz).2 hzs)
  exact (original_localized_green_chart_derivative hΩ hΩb hgraph hSc hS T hT
    (hTi.differentiable one_ne_zero) (fun z hz => (hsub hz).1)
    χ hχ hχΩ hdis hf hpoint).mono_of_mem_nhdsWithin hnhds

theorem original_localized_green_fderivWithin {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (χ : Plane → ℝ) (hχ : Continuous χ) (hχΩ : tsupport χ ⊆ Ω)
    {f : Plane → ℝ} (hf : IntegrableOn f Ω)
    {x : Plane} (hx : x ∈ closure Ω) (hsep : x ∉ tsupport χ) :
    fderivWithin ℝ (fun z => ∫ y in Ω, (χ y * canonicalGreen hΩ hΩb hgraph (z,y))*f y) (closure Ω) x =
      ∫ y in Ω, f y • (χ y • canonicalSpatialDerivative hΩ hΩb hgraph (x,y)) :=
  (original_localized_green_hasFDerivWithinAt hΩ hΩb hgraph χ hχ hχΩ hf hx hsep).fderivWithin
    (finite_C4_uniqueDiffOn_closure hΩ hΩb hgraph x hx)

/-- Both the values and the genuine within gradients of the same localized
Green integral converge uniformly on the original compact target set. This
still does not identify this integral with the Dirichlet inverse. -/
theorem original_localized_green_value_gradient_uniform {Ω K : Set Plane}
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
      |∫ y in Ω, (χ y * canonicalGreen hΩ hΩb hgraph (x,y))*f n y| +
      ‖fderivWithin ℝ (fun z => ∫ y in Ω, (χ y * canonicalGreen hΩ hΩb hgraph (z,y))*f n y) (closure Ω) x‖ < ε := by
  intro ε hε
  have hval := original_localized_green_uniform hΩ hΩb hgraph hKc hK χ hχ hχΩ hsep
    f hf hC hmass hweak (ε/2) (half_pos hε)
  have hgrad := original_localized_green_operator_uniform hΩ hΩb hgraph hKc hK χ hχ hχΩ hsep
    f hf hC hmass hweak (ε/2) (half_pos hε)
  filter_upwards [hval,hgrad] with n hn hd
  intro x hx
  rw [original_localized_green_fderivWithin hΩ hΩb hgraph χ hχ hχΩ (hf n) (hK hx)
    (fun hxs => disjoint_left.mp hsep hx hxs)]
  linarith [hn x hx,hd x hx]

end RadialPower.SignedGreen
