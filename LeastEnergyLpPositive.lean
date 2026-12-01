import LeastEnergyLpAbsolute
import LeastEnergyYoungRange
import GreenQuotientWeakPositivity
import GreenQuotientInfimum
import PlanarPDE

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
namespace PlanarPDE.LeastEnergy
open GreenQuotient RadialPower.ProjectedLinear
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem lp_nonneg_iff_posPart_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : ℝ≥0∞} (f : Lp ℝ s μ) :
    (∀ᵐ x ∂μ, 0 ≤ f x) ↔ Lp.posPart f = f := by
  constructor
  · intro hf
    apply Lp.ext
    filter_upwards [Lp.coeFn_posPart f,hf] with x he hx
    exact he.trans (max_eq_left hx)
  · intro hf
    have he := Lp.coeFn_posPart f
    rw [hf] at he
    filter_upwards [he] with x hx
    exact (le_max_right (f x) 0).trans_eq hx.symm

/-- Pointwise absolute domination for the genuine bounded-source inverse,
transferred to its actual target Lp representative. -/
theorem boundedGreenToLp_abs_domination {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] (s : ℝ≥0∞) [Fact (1 ≤ s)]
    (f : Lp ℝ ∞ (volume.restrict Ω)) :
    ∀ᵐ x ∂volume.restrict Ω,
      |boundedGreenToLp hΩ hb hg s f x| ≤ boundedGreenToLp hΩ hb hg s (lpAbs f) x := by
  have hF := closedDatumLpOperator_coeFn hΩ s (boundedGreenOperator hΩ hb hg f)
  have hA := closedDatumLpOperator_coeFn hΩ s (boundedGreenOperator hΩ hb hg (lpAbs f))
  have he := boundedGreen_congr_ae hΩ hb hg (Lp.memLp (lpAbs f))
    (Lp.memLp f).norm (lpAbs_coeFn f)
  have hcomp := boundedDirichletRep_abs_le hΩ hb hg (Lp.memLp f)
  filter_upwards [hF,hA,ae_restrict_mem hΩ.measurableSet] with x hxF hxA hx
  change |closedDatumLpOperator hΩ s (boundedGreenOperator hΩ hb hg f) x| ≤
    closedDatumLpOperator hΩ s (boundedGreenOperator hΩ hb hg (lpAbs f)) x
  rw [hxF,hxA,closedDatumExtension_apply _ x (subset_closure hx),
    closedDatumExtension_apply _ x (subset_closure hx)]
  change |boundedGreen hΩ hb hg f (Lp.memLp f) ⟨x,subset_closure hx⟩| ≤
    boundedGreen hΩ hb hg (lpAbs f) (Lp.memLp (lpAbs f)) ⟨x,subset_closure hx⟩
  rw [he]
  exact hcomp x (subset_closure hx)

/-- Positivity and absolute domination pass from bounded sources to the
same full Lr extension. The closed nonnegative cone is described using the
continuous positive-part map, so no pointwise convergence is assumed. -/
theorem greenLpOperator_abs_domination {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] (r s : ℝ≥0∞)
    [Fact (1 ≤ r)] [Fact (1 ≤ s)] (hr : r ≠ ∞)
    (hbound : ∃C : ℝ, ∀f : Lp ℝ ∞ (volume.restrict Ω),
      ‖boundedGreenToLp hΩ hb hg s f‖ ≤ C*‖linftyInclusion (volume.restrict Ω) r f‖)
    (f : Lp ℝ r (volume.restrict Ω)) :
    ∀ᵐ x ∂volume.restrict Ω,
      |greenLpOperator hΩ hb hg r s f x| ≤ greenLpOperator hΩ hb hg r s (lpAbs f) x := by
  let T := greenLpOperator hΩ hb hg r s
  let d : Lp ℝ r (volume.restrict Ω) → Lp ℝ s (volume.restrict Ω) :=
    fun g => T (lpAbs g)-lpAbs (T g)
  have hd : Continuous d :=
    (T.continuous.comp lpAbs_continuous).sub (lpAbs_continuous.comp T.continuous)
  have hc : IsClosed {g | Lp.posPart (d g) = d g} :=
    isClosed_eq (Lp.continuous_posPart.comp hd) hd
  have hrange : Set.range (linftyInclusion (volume.restrict Ω) r) ⊆
      {g | Lp.posPart (d g) = d g} := by
    rintro _ ⟨g,rfl⟩
    apply (lp_nonneg_iff_posPart_eq _).mp
    have he : d (linftyInclusion (volume.restrict Ω) r g) =
        boundedGreenToLp hΩ hb hg s (lpAbs g)-lpAbs (boundedGreenToLp hΩ hb hg s g) := by
      dsimp only [d,T]
      rw [lpAbs_inclusion,greenLpOperator_on_bounded hΩ hb hg r s hr hbound,
        greenLpOperator_on_bounded hΩ hb hg r s hr hbound]
    rw [he]
    filter_upwards [Lp.coeFn_sub (boundedGreenToLp hΩ hb hg s (lpAbs g))
      (lpAbs (boundedGreenToLp hΩ hb hg s g)),
      lpAbs_coeFn (boundedGreenToLp hΩ hb hg s g),
      boundedGreenToLp_abs_domination hΩ hb hg s g] with x hsub habs hle
    rw [hsub,Pi.sub_apply,habs]
    exact sub_nonneg.mpr hle
  have hclosed := closure_minimal hrange hc ((linftyInclusion_denseRange _ r hr) f)
  have hn := (lp_nonneg_iff_posPart_eq (d f)).mpr hclosed
  filter_upwards [hn,Lp.coeFn_sub (T (lpAbs f)) (lpAbs (T f)),lpAbs_coeFn (T f)]
    with x hx hsub habs
  change 0 ≤ (T (lpAbs f)-lpAbs (T f)) x at hx
  rw [hsub,Pi.sub_apply,habs] at hx
  exact sub_nonneg.mp hx

theorem greenLpOperator_abs_norm_and_nonneg {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] (r s : ℝ≥0∞)
    [Fact (1 ≤ r)] [Fact (1 ≤ s)] (hr : r ≠ ∞)
    (hbound : ∃C : ℝ, ∀f : Lp ℝ ∞ (volume.restrict Ω),
      ‖boundedGreenToLp hΩ hb hg s f‖ ≤ C*‖linftyInclusion (volume.restrict Ω) r f‖)
    (f : Lp ℝ r (volume.restrict Ω)) :
    ‖greenLpOperator hΩ hb hg r s f‖ ≤ ‖greenLpOperator hΩ hb hg r s (lpAbs f)‖ ∧
      ∀ᵐ x ∂volume.restrict Ω, 0 ≤ greenLpOperator hΩ hb hg r s (lpAbs f) x := by
  have hd := greenLpOperator_abs_domination hΩ hb hg r s hr hbound f
  refine ⟨Lp.norm_le_norm_of_ae_le ?_,hd.mono (fun x hx => (abs_nonneg _).trans hx)⟩
  filter_upwards [hd] with x hx
  simpa only [Real.norm_eq_abs] using hx.trans (le_abs_self _)

/-- For a bounded actual domain every strict finite Young range supplies the
bound used above internally. This is an assertion about the actual inverse,
not a positivity assumption on an arbitrary operator. -/
theorem actual_greenLpOperator_abs_domination (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    [IsFiniteMeasure (volume.restrict D.region)] {r s : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal s)]
    (hr : 1 < r) (hrs : r < s)
    (f : Lp ℝ (ENNReal.ofReal r) (volume.restrict D.region)) :
    let T := greenLpOperator D.isOpen (D.compact.isBounded.subset subset_closure) hg
      (ENNReal.ofReal r) (ENNReal.ofReal s)
    (∀ᵐ x ∂volume.restrict D.region, |T f x| ≤ T (lpAbs f) x) ∧
      ‖T f‖ ≤ ‖T (lpAbs f)‖ ∧
      ∀ᵐ x ∂volume.restrict D.region, 0 ≤ T (lpAbs f) x := by
  let hb := D.compact.isBounded.subset subset_closure
  have hdiam : ∀x∈closure D.region, ∀y∈D.region,
      ‖x-y‖ < Metric.diam (closure D.region)+1 := by
    intro x hx y hy
    rw [← dist_eq_norm]
    exact (Metric.dist_le_diam_of_mem D.compact.isBounded hx (subset_closure hy)).trans_lt
      (by linarith)
  obtain ⟨C,hC⟩ := boundedGreenToLp_has_norm_bound D.isOpen hb hg
    (by positivity : 0 < Metric.diam (closure D.region)+1) hr hrs hdiam
  exact ⟨greenLpOperator_abs_domination D.isOpen hb hg _ _ ENNReal.ofReal_ne_top ⟨C,hC⟩ f,
    greenLpOperator_abs_norm_and_nonneg D.isOpen hb hg _ _ ENNReal.ofReal_ne_top ⟨C,hC⟩ f⟩

/-- Replacing an attained normalized minimizer by its actual absolute value
preserves both normalizations. The quotient inequality forces equality in
the positive inverse's norm domination. -/
theorem actual_normalized_green_minimizer_abs (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    [IsFiniteMeasure (volume.restrict D.region)] {r s : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal s)]
    (hr : 1 < r) (hrs : r < s)
    (f : Lp ℝ (ENNReal.ofReal r) (volume.restrict D.region))
    (hS : 0 < normQuotientInf (greenLpOperator D.isOpen
      (D.compact.isBounded.subset subset_closure) hg (ENNReal.ofReal r) (ENNReal.ofReal s)))
    (hfnorm : ‖f‖ = normQuotientInf (greenLpOperator D.isOpen
      (D.compact.isBounded.subset subset_closure) hg (ENNReal.ofReal r) (ENNReal.ofReal s)))
    (hTf : ‖greenLpOperator D.isOpen (D.compact.isBounded.subset subset_closure) hg
      (ENNReal.ofReal r) (ENNReal.ofReal s) f‖ = 1) :
    let T := greenLpOperator D.isOpen (D.compact.isBounded.subset subset_closure) hg
      (ENNReal.ofReal r) (ENNReal.ofReal s)
    ‖lpAbs f‖ = normQuotientInf T ∧ ‖T (lpAbs f)‖ = 1 ∧
      (∀ᵐ x ∂volume.restrict D.region, 0 ≤ lpAbs f x) ∧
      ∀ᵐ x ∂volume.restrict D.region, 0 ≤ T (lpAbs f) x := by
  let T := greenLpOperator D.isOpen (D.compact.isBounded.subset subset_closure) hg
    (ENNReal.ofReal r) (ENNReal.ofReal s)
  obtain ⟨_ha,hdom,hpos⟩ := actual_greenLpOperator_abs_domination D hg hr hrs f
  change ‖T f‖ = 1 at hTf
  change ‖T f‖ ≤ ‖T (lpAbs f)‖ at hdom
  have hnorm : ‖lpAbs f‖ = normQuotientInf T := (lpAbs_norm f).trans hfnorm
  have hne : lpAbs f ≠ 0 := norm_pos_iff.mp (hnorm.symm ▸ hS)
  have hq := normQuotientInf_le_trial T hne
  rw [hnorm] at hq
  have hge : 1 ≤ ‖T (lpAbs f)‖ := hTf ▸ hdom
  have hle : ‖T (lpAbs f)‖ ≤ 1 := by
    have hh := (le_div_iff₀ (zero_lt_one.trans_le hge)).mp hq
    nlinarith
  exact ⟨hnorm,le_antisymm hle hge,lpAbs_nonneg f,hpos⟩

end PlanarPDE.LeastEnergy
