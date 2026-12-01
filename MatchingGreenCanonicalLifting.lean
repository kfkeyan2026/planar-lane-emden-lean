import MatchingGreenLiftingOperator
import MatchingGreenLocalLogLifting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The actual extension of any genuine logarithmic boundary lifting is
exactly the accepted canonical Green regular part on the full closure. -/
theorem lifting_eq_greenRegularPart {Ω : Set V} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (f : liftingData) {ξ : V} (hξ : ξ ∈ Ω)
    (hb : EqOn (f : V → ℝ) (fun x => Real.log (1/‖x-ξ‖)/(2*Real.pi)) (frontier Ω)) :
    EqOn (lifting hΩ hΩb hgraph f) (greenRegularPart hΩ hΩb hgraph ξ hξ) (closure Ω) := by
  obtain ⟨hH,hHH,hHb⟩ := lifting_spec hΩ hΩb hgraph f
  obtain ⟨hG,hGH,hGb,_⟩ := greenRegularPart_spec hΩ hΩb hgraph ξ hξ
  exact harmonic_unique_on_closure hΩ hΩb hH.continuousOn hG.continuousOn hHH hGH
    (fun x hx => (hHb hx).trans ((hb hx).trans (hGb hx).symm))

/-- A single fixed cutoff realizes the canonical Green regular part for every
pole in an actual common neighborhood, not just one individually chosen pole. -/
theorem localLogLifting_eq_greenRegularPart {Ω : Set V} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {ξ₀ : V} {d : ℝ} (hd : 0 < d) (hball : ball ξ₀ d ⊆ Ω)
    {ξ : V} (hξ : ξ ∈ ball ξ₀ (d/8)) :
    let f : liftingData := ⟨fun x => localLogLifting ξ₀ d hd (ξ,x),
      localLogLifting_slice_contDiff ξ₀ hd hξ 4⟩
    ∀ hξΩ : ξ ∈ Ω,
      EqOn (lifting hΩ hΩb hgraph f) (greenRegularPart hΩ hΩb hgraph ξ hξΩ) (closure Ω) := by
  intro f hξΩ
  exact lifting_eq_greenRegularPart hΩ hΩb hgraph f hξΩ
    (localLogLifting_boundary hΩ hd hball ξ)

/-- The true linear extension obeys a common uniform norm bound in terms of
actual lifting jets. No Banach topology on an artificial C4 space is assumed. -/
theorem liftingMap_uniform_norm {Ω : Set V} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) :
    let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩb.isCompact_closure
    ∃ K : Set V, IsCompact K ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (f : liftingData) (M : ℝ), 0 ≤ M →
      (∀ x ∈ K, ∀ n : ℕ, n ≤ 4 → ‖iteratedFDeriv ℝ n (f : V → ℝ) x‖ ≤ M) →
      ‖liftingMap hΩ hΩb hgraph f‖ ≤ C*M := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩb.isCompact_closure
  obtain ⟨K,hK,C,hC,hb⟩ := lifting_uniform_jets hΩ hΩb hgraph
    (α := 1/2) (by norm_num) (by norm_num)
  refine ⟨K,hK,C,hC,?_⟩
  intro f M hM hj
  apply (ContinuousMap.norm_le _ (mul_nonneg hC.le hM)).mpr
  intro x
  have he := (hb f M hM hj 0 (by omega)).1 x x.property
  change ‖lifting hΩ hΩb hgraph f x‖ ≤ C*M
  simpa only [norm_iteratedFDerivWithin_zero] using he

end RadialPower.MatchingGreen
