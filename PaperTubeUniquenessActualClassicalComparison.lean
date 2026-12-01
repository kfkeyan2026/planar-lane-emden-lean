import TubeUniquenessArchonEnlargedBall
import PaperTubeUniquenessActualEnlarged
import PaperTubeUniquenessProjectedEquation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeUniqueness
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  Residual ProjectionCell ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A positive classical solution in any fixed enlarged exponential tube,
with the original literal zero moments, is exactly the given constructed
solution on the closure. The original sum norm is used in the hypothesis,
and the actual constructed multipliers are forced to vanish. -/
theorem actual_classical_solution_enlarged_comparison {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    {k₀ k₁ m l u ρ H Cg Cr σ η Ccorr M : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0  ≤  H) (hCg : 0  ≤  Cg) (hCr : 0  ≤  Cr)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ξ∈K,∀i j,i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η  ≤  m-2-σ)
    {χ : ℝ → ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠs in 𝓝 (0 : ℝ),χ s=1) (hcut : ∀s,3*ρ ≤ s → χ s=0)
    (hM : 0 < M) :
    ∃P : ℝ,0 < P ∧
    ∀d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
    ∀a : ActualNonlinearCorrection d χ η Ccorr,
    ∀z : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ), ∀U V : E → ℝ,
      (∀x : closure Ω,z.1 x=U x ∧ z.2 x=V x) →
      ContDiffOn ℝ 2 U Ω → ContDiffOn ℝ 2 V Ω →
      ContinuousOn U (closure Ω) → ContinuousOn V (closure Ω) →
      EqOn U (fun _=>0) (frontier Ω) → EqOn V (fun _=>0) (frontier Ω) →
      (∀x∈Ω,0 < U x ∧ 0 < V x) →
      (∀x∈Ω,-Laplacian.laplacian U x=(V x)^d.p ∧
        -Laplacian.laplacian V x=(U x)^(d.κ*d.p)) →
      (∀μ : Fin N×Fin 2,∫x in Ω,d.testingWeight χ μ x*
        (closedDatumExtension z.1 x+closedDatumExtension z.2 x-(d.sumU x+d.sumV x))=0) →
      ‖z.1-d.closedU‖+‖z.2-d.closedV‖ ≤ M*(Real.exp (-(d.p*concentrationRate d.κ)))^η →
      EqOn U (fun x=>d.sumU x+a.φ x) (closure Ω) ∧
      EqOn V (fun x=>d.sumV x+a.ψ x) (closure Ω) ∧ a.c=0 := by
  obtain ⟨P,hP,hUnique⟩ := actual_background_enlarged_nonlinear_uniqueness
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ hnear hcut hM
  refine ⟨P,hP,?_⟩
  intro d hp a z U V hz hU2 hV2 hUc hVc hU0 hV0 hpos he horth hsmall
  have hnorm : ‖z-(d.closedU,d.closedV)‖ ≤ M*(Real.exp (-(d.p*concentrationRate d.κ)))^η := by
    rw [Prod.norm_def]
    exact (max_le (le_add_of_nonneg_right (norm_nonneg (z.2-d.closedV)))
      (le_add_of_nonneg_left (norm_nonneg (z.1-d.closedU)))).trans hsmall
  obtain ⟨hpair,hc⟩ := hUnique d hp a (z-(d.closedU,d.closedV)) 0 hnorm
    (classical_solution_projected_equation d χ z hz hU2 hV2 hUc hVc hU0 hV0 hpos he horth)
  refine ⟨?_,?_,hc.symm⟩
  · intro x hx
    have hh := congrArg (fun v : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)=>v.1 ⟨x,hx⟩) hpair
    change z.1 ⟨x,hx⟩-d.sumU x=a.φ x at hh
    rw [(hz ⟨x,hx⟩).1] at hh
    dsimp only
    linarith
  · intro x hx
    have hh := congrArg (fun v : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)=>v.2 ⟨x,hx⟩) hpair
    change z.2 ⟨x,hx⟩-d.sumV x=a.ψ x at hh
    rw [(hz ⟨x,hx⟩).2] at hh
    dsimp only
    linarith

end PlanarArxiv.Construction
