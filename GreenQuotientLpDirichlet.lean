import GreenQuotientLpTesting
import LinearWeakGreenTesting
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace PlanarPDE.GreenQuotient
open RadialPower.ProjectedLinear RadialPower.ProjectionWeak
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
  (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
  [IsFiniteMeasure (volume.restrict Ω)] (r s : ℝ≥0∞)
  [Fact (1 ≤ r)] [Fact (1 ≤ s)] (hr : r ≠ (∞ : ℝ≥0∞))
  (hbound : ∃C : ℝ, ∀f : Lp ℝ ∞ (volume.restrict Ω),
    ‖boundedGreenToLp hΩ hb hg s f‖ ≤ C * ‖linftyInclusion (volume.restrict Ω) r f‖)

include hr hbound in
/-- The full-Lr extension retains the actual zero-Dirichlet transposition
identity against every bounded source and its genuine H01 Dirichlet solution. -/
theorem greenLpOperator_transposition (f : Lp ℝ r (volume.restrict Ω))
    (g : Lp ℝ ∞ (volume.restrict Ω)) :
    (∫x in Ω, f x * boundedGreenToLp hΩ hb hg ∞ g x) =
      ∫x in Ω, greenLpOperator hΩ hb hg r s f x * g x := by
  refine (linftyInclusion_denseRange (volume.restrict Ω) r hr).induction_on f ?_ ?_
  · exact isClosed_eq
      (continuous_lp_integral_mul _ r _ (Lp.memLp (boundedGreenToLp hΩ hb hg ∞ g)))
      ((continuous_lp_integral_mul _ s _ (Lp.memLp g)).comp
        (greenLpOperator hΩ hb hg r s).continuous)
  · intro b
    rw [greenLpOperator_on_bounded hΩ hb hg r s hr hbound]
    have he := (isH01Poisson_reciprocity
      (boundedGreenToLp_poisson hΩ hb hg s b)
      (boundedGreenToLp_poisson hΩ hb hg ∞ g)).2.2
    rw [integral_congr_ae (by
      filter_upwards [linftyInclusion_coeFn (volume.restrict Ω) r b] with x hx
      exact congrArg (fun a => a * boundedGreenToLp hΩ hb hg ∞ g x) hx)]
    simpa only [mul_comm] using he

include hr hbound in
/-- The full-Lr extension satisfies the literal distributional Poisson
equation. Derivatives are placed only on actual compact C2 test functions. -/
theorem greenLpOperator_distribution (f : Lp ℝ r (volume.restrict Ω))
    (φ : E → ℝ) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) :
    (∫x in Ω, f x * φ x) =
      ∫x in Ω, greenLpOperator hΩ hb hg r s f x * (-Laplacian.laplacian φ x) := by
  have hφtop : MemLp φ ∞ (volume.restrict Ω) :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  have hLc : Continuous (Laplacian.laplacian φ) :=
    continuous_iff_continuousAt.mpr (fun _ => hφ.contDiffAt.continuousAt_laplacian)
  have hLcompact : HasCompactSupport (Laplacian.laplacian φ) :=
    hc.isCompact.of_isClosed_subset (isClosed_tsupport _) 
      (DifferentialGeometry.Analysis.tsupport_laplacian_subset φ)
  have hLtop : MemLp (fun x => -Laplacian.laplacian φ x) ∞ (volume.restrict Ω) :=
    ((hLc.memLp_of_hasCompactSupport hLcompact).mono_measure Measure.restrict_le_self).neg
  refine (linftyInclusion_denseRange (volume.restrict Ω) r hr).induction_on f ?_ ?_
  · exact isClosed_eq (continuous_lp_integral_mul _ r φ hφtop)
      ((continuous_lp_integral_mul _ s _ hLtop).comp
        (greenLpOperator hΩ hb hg r s).continuous)
  · intro b
    rw [greenLpOperator_on_bounded hΩ hb hg r s hr hbound]
    have he := (weak_green_compact_C2_test hΩ hb
      (boundedGreenToLp_poisson hΩ hb hg s b) hφ hc hs).2.2
    rw [integral_congr_ae (by
      filter_upwards [linftyInclusion_coeFn (volume.restrict Ω) r b] with x hx
      exact congrArg (fun a => a * φ x) hx)]
    exact he

omit [IsFiniteMeasure (volume.restrict Ω)] in
private theorem lp_eq_zero_of_smooth_pairing (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (f : Lp ℝ p (volume.restrict Ω))
    (htest : ∀φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫x in Ω, f x * φ x) = 0) : f = 0 := by
  apply Lp.ext
  have he : (f : E → ℝ) =ᵐ[volume.restrict Ω] (0 : E → ℝ) := by
    change ∀ᵐx ∂volume.restrict Ω, f x = 0
    rw [ae_restrict_iff' hΩ.measurableSet]
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · exact locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp f).locallyIntegrable hp.out)
    · intro φ hφ hc hs
      have hz : ∀x, x ∉ Ω → φ x • f x = 0 := by
        intro x hx
        have hzero : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht))
        rw [hzero, zero_smul]
      rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hz]
      simpa only [smul_eq_mul, mul_comm] using htest φ hφ hc hs
  exact he.trans (Lp.coeFn_zero ℝ p (volume.restrict Ω)).symm

include hr hbound in
/-- Injectivity is a consequence of the actual PDE, not a separate operator
assumption. In particular, nonzero source functions have nonzero images. -/
theorem greenLpOperator_injective : Function.Injective (greenLpOperator hΩ hb hg r s) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  change greenLpOperator hΩ hb hg r s f = 0 at hf
  apply lp_eq_zero_of_smooth_pairing hΩ f
  intro φ hφ hc hs
  rw [greenLpOperator_distribution hΩ hb hg r s hr hbound f φ
    (hφ.of_le (by norm_cast)) hc hs, hf]
  calc
    (∫x in Ω, (0 : Lp ℝ s (volume.restrict Ω)) x * (-Laplacian.laplacian φ x)) =
        ∫x in Ω, (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero ℝ s (volume.restrict Ω)] with x hx
      simp only [hx, Pi.zero_apply, zero_mul]
    _ = 0 := by simp only [integral_zero]

include hr hbound in
/-- The zero-Dirichlet transposition condition uniquely determines the full
Lp solution; it rules out adding any nonzero harmonic boundary component. -/
theorem greenLpOperator_unique_transposition (f : Lp ℝ r (volume.restrict Ω))
    (u : Lp ℝ s (volume.restrict Ω))
    (hu : ∀g : Lp ℝ ∞ (volume.restrict Ω),
      (∫x in Ω, f x * boundedGreenToLp hΩ hb hg ∞ g x) = ∫x in Ω, u x * g x) :
    u = greenLpOperator hΩ hb hg r s f := by
  apply sub_eq_zero.mp
  apply lp_eq_zero_of_smooth_pairing hΩ
  intro φ hφ hc _hs
  have hφtop : MemLp φ ∞ (volume.restrict Ω) :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  have he := (hu (hφtop.toLp φ)).symm.trans
    (greenLpOperator_transposition hΩ hb hg r s hr hbound f (hφtop.toLp φ))
  have he' : (∫x in Ω, u x * φ x) =
      ∫x in Ω, greenLpOperator hΩ hb hg r s f x * φ x := by
    convert he using 1 <;> apply integral_congr_ae
    · filter_upwards [hφtop.coeFn_toLp] with x hx
      rw [hx]
    · filter_upwards [hφtop.coeFn_toLp] with x hx
      rw [hx]
  calc
    (∫x in Ω, (u-greenLpOperator hΩ hb hg r s f) x * φ x) =
        ∫x in Ω, u x * φ x - greenLpOperator hΩ hb hg r s f x * φ x := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub u (greenLpOperator hΩ hb hg r s f)] with x hx
      simp only [hx, Pi.sub_apply, sub_mul]
    _ = (∫x in Ω, u x * φ x) -
        ∫x in Ω, greenLpOperator hΩ hb hg r s f x * φ x :=
      integral_sub (integrable_lp_mul_bounded _ s φ hφtop u)
        (integrable_lp_mul_bounded _ s φ hφtop _)
    _ = 0 := sub_eq_zero.mpr he'

end PlanarPDE.GreenQuotient
