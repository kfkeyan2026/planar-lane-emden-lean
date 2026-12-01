import GreenQuotientWeakPositivity
import GreenQuotientNewtonUpper
import GreenQuotientPotentialNorm
import GreenQuotientLpExtension

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.GreenQuotient
open RadialPower.SignedGreen RadialPower.ProjectedLinear
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The sharp Gamma bound for the actual bounded-source Dirichlet inverse.
All potential domination and convolution estimates are supplied internally. -/
theorem boundedGreenToLp_sharp_norm_bound {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)]
    {D r h s : ℝ} [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal s)]
    (hD : 0 < D) (hr : 0 < r) (hh : 0 < h) (hs : 1 < s)
    (hrs : r < s) (hhs : h < s) (hexp : 1+1/s = 1/r+1/h)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ Ω, ‖x-y‖ < D)
    (f : Lp ℝ ∞ (volume.restrict Ω)) :
    ‖boundedGreenToLp hΩ hb hg (ENNReal.ofReal s) f‖ ≤
      ((Real.pi*D^2*Real.Gamma (h+1))^(1/h)/(4*Real.pi)) *
        ‖linftyInclusion (volume.restrict Ω) (ENNReal.ofReal r) f‖ := by
  let u := boundedDirichletRep hΩ hb hg f (Lp.memLp f)
  have hu := boundedDirichletRep_spec hΩ hb hg f (Lp.memLp f)
  have ha : MemLp (fun x => |f x|) ∞ (volume.restrict Ω) := (Lp.memLp f).norm
  have hA := boundedDirichletRep_spec hΩ hb hg (fun x => |f x|) ha
  have hpot := bounded_weak_dirichlet_le_logarithmic_potential hΩ hb hD
    (M := (eLpNorm (fun x => |f x|) ∞ (volume.restrict Ω)).toReal)
    ENNReal.toReal_nonneg (fun x hx y hy => (hdiam x hx y hy).le)
    (ha.integrable (by simp)) (memLp_top_ae_abs_bound ha)
    (fun x _ => abs_nonneg (f x)) hA.2.1
    (hA.1.mono subset_closure) hA.1.continuousOn hA.2.2.1
  have habs := boundedDirichletRep_abs_le hΩ hb hg (Lp.memLp f)
  have hfr : MemLp (f : E → ℝ) (ENNReal.ofReal r) (volume.restrict Ω) :=
    (Lp.memLp f).mono_exponent le_top
  have hum : AEStronglyMeasurable u (volume.restrict Ω) :=
    (hu.1.continuousOn.mono subset_closure).aestronglyMeasurable hΩ.measurableSet
  have hnorm := logarithmic_potential_norm_bound hΩ.measurableSet hD hr hh hs hrs hhs
    hexp (fun x hx y hy => hdiam x (subset_closure hx) y hy)
    (Lp.stronglyMeasurable f).measurable hfr hum
    (fun x hx => (habs x (subset_closure hx)).trans (hpot x (subset_closure hx)).2)
  have he : (boundedGreenToLp hΩ hb hg (ENNReal.ofReal s) f : E → ℝ) =ᵐ[volume.restrict Ω] u := by
    have he' := closedDatumLpOperator_coeFn hΩ (ENNReal.ofReal s) (boundedGreenOperator hΩ hb hg f)
    filter_upwards [he', ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
    rw [closedDatumExtension_apply _ x (subset_closure hxΩ)] at hx
    exact hx
  have hleft : ‖boundedGreenToLp hΩ hb hg (ENNReal.ofReal s) f‖ =
      lpNorm u (ENNReal.ofReal s) (volume.restrict Ω) := by
    rw [Lp.norm_def, eLpNorm_congr_ae he, toReal_eLpNorm hum]
  have hright : ‖linftyInclusion (volume.restrict Ω) (ENNReal.ofReal r) f‖ =
      lpNorm (f : E → ℝ) (ENNReal.ofReal r) (volume.restrict Ω) := by
    rw [Lp.norm_def, eLpNorm_congr_ae (linftyInclusion_coeFn _ _ f),
      toReal_eLpNorm hfr.aestronglyMeasurable]
  rw [hleft, hright]
  exact hnorm.2

end PlanarPDE.GreenQuotient
