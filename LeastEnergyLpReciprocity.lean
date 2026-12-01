import LeastEnergyLpPairing
import LeastEnergyYoungRange
import GreenQuotientLpDirichlet

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace PlanarPDE.GreenQuotient
open PlanarPDE.LeastEnergy RadialPower.ProjectedLinear
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Reciprocity of the actual complete-Lp inverses, first proved on bounded
sources by the true weak Dirichlet equations and then passed through both
dense source inclusions by the genuine continuous integral pairings. -/
theorem greenLpOperator_reciprocity
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)]
    (r rp s sp : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (1 ≤ rp)]
    [Fact (1 ≤ s)] [Fact (1 ≤ sp)]
    [ENNReal.HolderConjugate r rp] [ENNReal.HolderConjugate s sp]
    (hr : r ≠ ∞) (hsp : sp ≠ ∞)
    (hbr : ∃C : ℝ, ∀f : Lp ℝ ∞ (volume.restrict Ω),
      ‖boundedGreenToLp hΩ hb hg s f‖ ≤ C*‖linftyInclusion (volume.restrict Ω) r f‖)
    (hbsp : ∃C : ℝ, ∀f : Lp ℝ ∞ (volume.restrict Ω),
      ‖boundedGreenToLp hΩ hb hg rp f‖ ≤ C*‖linftyInclusion (volume.restrict Ω) sp f‖)
    (f : Lp ℝ r (volume.restrict Ω)) (g : Lp ℝ sp (volume.restrict Ω)) :
    realLpPairing (volume.restrict Ω) s sp (greenLpOperator hΩ hb hg r s f) g =
      realLpPairing (volume.restrict Ω) r rp f (greenLpOperator hΩ hb hg sp rp g) := by
  let B := realLpPairing (volume.restrict Ω) s sp
  let C := realLpPairing (volume.restrict Ω) r rp
  change B (greenLpOperator hΩ hb hg r s f) g = C f (greenLpOperator hΩ hb hg sp rp g)
  refine (linftyInclusion_denseRange (volume.restrict Ω) r hr).induction_on f ?_ ?_
  · exact isClosed_eq
      (((B.flip g).continuous).comp (greenLpOperator hΩ hb hg r s).continuous)
      ((C.flip (greenLpOperator hΩ hb hg sp rp g)).continuous)
  · intro b
    refine (linftyInclusion_denseRange (volume.restrict Ω) sp hsp).induction_on g ?_ ?_
    · exact isClosed_eq (B (greenLpOperator hΩ hb hg r s
          (linftyInclusion (volume.restrict Ω) r b))).continuous
        ((C (linftyInclusion (volume.restrict Ω) r b)).continuous.comp
          (greenLpOperator hΩ hb hg sp rp).continuous)
    · intro c
      rw [greenLpOperator_on_bounded hΩ hb hg r s hr hbr,
        greenLpOperator_on_bounded hΩ hb hg sp rp hsp hbsp]
      dsimp only [B,C]
      rw [realLpPairing_apply,realLpPairing_apply]
      have he := (isH01Poisson_reciprocity
        (boundedGreenToLp_poisson hΩ hb hg s b)
        (boundedGreenToLp_poisson hΩ hb hg rp c)).2.2
      calc
        (∫x in Ω, boundedGreenToLp hΩ hb hg s b x *
            linftyInclusion (volume.restrict Ω) sp c x) =
            ∫x in Ω, c x * boundedGreenToLp hΩ hb hg s b x := by
          apply integral_congr_ae
          filter_upwards [linftyInclusion_coeFn (volume.restrict Ω) sp c] with x hx
          rw [hx,mul_comm]
        _ = ∫x in Ω, b x * boundedGreenToLp hΩ hb hg rp c x := he.symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [linftyInclusion_coeFn (volume.restrict Ω) r b] with x hx
          rw [hx]

end PlanarPDE.GreenQuotient
