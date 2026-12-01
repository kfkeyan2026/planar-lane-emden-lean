import PaperTubeUniquenessFamilyForce
import PaperCorrectionClosedPair

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
namespace PlanarArxiv.Construction
open RadialPower Matching MatchingGreen Geometric ProjectedLinear LinearInverse
  NonlinearFixedPoint ProjectionCell ProjectionWeak Residual
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
  {hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m η C : ℝ}
  {K : Set (Fin N → E)} {χ : ℝ → ℝ}

def ActualNonlinearCorrection.correctedClosedPair
    {d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K}
    (a : ActualNonlinearCorrection d χ η C) : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ) :=
  (d.closedU,d.closedV)+a.closedPair

theorem ActualNonlinearCorrection.correctedClosedPair_apply
    {d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K}
    (a : ActualNonlinearCorrection d χ η C) (x : closure Ω) :
    a.correctedClosedPair.1 x=d.sumU x+a.φ x ∧
    a.correctedClosedPair.2 x=d.sumV x+a.ψ x := ⟨rfl,rfl⟩

theorem ActualNonlinearCorrection.closedPair_sum_norm
    {d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K}
    (a : ActualNonlinearCorrection d χ η C) :
    ‖a.closedPair.1‖+‖a.closedPair.2‖ ≤ C*(Real.exp (-(d.p*concentrationRate d.κ)))^η := by
  have h1 : ‖a.closedPair.1‖=starGauge Ω (fun _=>1) a.φ := by
    rw [←closedDatum_starGauge_one hb]
    exact starGauge_eq_of_eqOn (fun x hx=>a.closedPair_eq.1 (subset_closure hx))
  have h2 : ‖a.closedPair.2‖=starGauge Ω (fun _=>1) a.ψ := by
    rw [←closedDatum_starGauge_one hb]
    exact starGauge_eq_of_eqOn (fun x hx=>a.closedPair_eq.2 (subset_closure hx))
  rw [h1,h2]
  exact a.small

theorem ActualNonlinearCorrection.correctedClosedPair_moments
    {d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K}
    (a : ActualNonlinearCorrection d χ η C) (μ : Fin N × Fin 2) :
    (∫x in Ω,d.testingWeight χ μ x*
      (closedDatumExtension a.correctedClosedPair.1 x+
       closedDatumExtension a.correctedClosedPair.2 x-(d.sumU x+d.sumV x)))=0 := by
  rw [←a.horth μ]
  apply setIntegral_congr_fun hΩ.measurableSet
  intro x hx
  dsimp only
  rw [closedDatumExtension_apply _ x (subset_closure hx),
    closedDatumExtension_apply _ x (subset_closure hx)]
  rw [(a.correctedClosedPair_apply ⟨x,subset_closure hx⟩).1,
    (a.correctedClosedPair_apply ⟨x,subset_closure hx⟩).2]
  ring

theorem correctedClosedPair_eq_fields
    {d e : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K}
    (a : ActualNonlinearCorrection d χ η C) (b : ActualNonlinearCorrection e χ η C)
    (he : a.correctedClosedPair=b.correctedClosedPair) :
    EqOn (fun x=>d.sumU x+a.φ x) (fun x=>e.sumU x+b.φ x) (closure Ω) ∧
    EqOn (fun x=>d.sumV x+a.ψ x) (fun x=>e.sumV x+b.ψ x) (closure Ω) := by
  constructor <;> intro x hx
  · have hh := congrArg (fun z : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)=>z.1 ⟨x,hx⟩) he
    exact hh
  · have hh := congrArg (fun z : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)=>z.2 ⟨x,hx⟩) he
    exact hh

end PlanarArxiv.Construction
