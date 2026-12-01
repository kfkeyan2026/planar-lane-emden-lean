import RobinMinimumLocalizedPairing
import RobinMinimumPairingApproximation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.RobinMinimum
open GreenQuotient LeastEnergy RadialPower.MatchingGreen RadialPower.ProjectedLinear
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- Exact bounded representative identity for the same full-source Green
pairing. The actual norm bound is explicit in this generic interface. -/
theorem green_pairing_eq_bounded_dirichlet
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)]
    (r s t : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (1 ≤ s)] [Fact (1 ≤ t)] (hr : r≠∞)
    (hbound : ∃C : ℝ,∀f : Lp ℝ ∞ (volume.restrict Ω),
      ‖boundedGreenToLp hΩ hb hg s f‖≤C*‖linftyInclusion (volume.restrict Ω) r f‖)
    (F G : Lp ℝ ∞ (volume.restrict Ω)) (f g : Plane→ℝ)
    (hf : MemLp f ∞ (volume.restrict Ω))
    (hF : F=ᵐ[volume.restrict Ω] f) (hG : G=ᵐ[volume.restrict Ω] g) :
    (∫x in Ω,greenLpOperator hΩ hb hg r s (linftyInclusion (volume.restrict Ω) r F) x*
      linftyInclusion (volume.restrict Ω) t G x)=
    ∫x in Ω,boundedDirichletRep hΩ hb hg f hf x*g x := by
  have hFeq : F=hf.toLp f := Lp.ext (hF.trans (MemLp.coeFn_toLp hf).symm)
  rw [greenLpOperator_on_bounded hΩ hb hg r s hr hbound]
  apply integral_congr_ae
  have he := closedDatumLpOperator_coeFn hΩ s (boundedGreenOperator hΩ hb hg F)
  filter_upwards [he,linftyInclusion_coeFn (volume.restrict Ω) t G,hG,
    ae_restrict_mem hΩ.measurableSet] with x hx hy hz hxΩ
  change (closedDatumLpOperator hΩ s (boundedGreenOperator hΩ hb hg F)) x*_= _
  rw [hx,hy,hz,closedDatumExtension_apply _ x (subset_closure hxΩ),hFeq,
    boundedGreenOperator_representation hΩ hb hg hf]

theorem green_pairing_eq_localized_integral
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)]
    (r s t : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (1 ≤ s)] [Fact (1 ≤ t)] (hr : r≠∞)
    (hbound : ∃C : ℝ,∀f : Lp ℝ ∞ (volume.restrict Ω),
      ‖boundedGreenToLp hΩ hb hg s f‖≤C*‖linftyInclusion (volume.restrict Ω) r f‖)
    (χ : Plane→ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ⊆Ω)
    (f g : Plane→ℝ) (hf : MemLp f ∞ (volume.restrict Ω))
    (hχf : MemLp (fun x=>χ x*f x) ∞ (volume.restrict Ω))
    (F G : Lp ℝ ∞ (volume.restrict Ω))
    (hF : F=ᵐ[volume.restrict Ω] fun x=>χ x*f x)
    (hG : G=ᵐ[volume.restrict Ω] fun x=>χ x*g x) :
    (∫x in Ω,greenLpOperator hΩ hb hg r s (linftyInclusion (volume.restrict Ω) r F) x*
      linftyInclusion (volume.restrict Ω) t G x)=
      ∫x in Ω,∫y in Ω,canonicalGreen hΩ hb hg (x,y)*(χ y*f y)*(χ x*g x) := by
  rw [green_pairing_eq_bounded_dirichlet hΩ hb hg r s t hr hbound F G _ _ hχf hF hG]
  exact bounded_dirichlet_double_cutoff_pairing hΩ hb hg χ hχ hc hs hf hχf g

end PlanarPDE.RobinMinimum

