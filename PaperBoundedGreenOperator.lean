import PaperBoundedGreenWeak
import PaperClosedGreenC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal BoundedContinuousFunction
namespace PlanarArxiv.GreenOperator
open PlanarPDE.NormalizedBoundary
open RadialPower.ProjectedLinear RadialPower.ProjectedLinear.SmoothLp
open RadialPower.ProjectionWeak RadialPower.SignedGreen
local notation "E" => PlanarPDE.Plane
variable (D : PlanarPDE.Domain)
local notation "μ" => volume.restrict D.region
local notation "r" => ENNReal.ofReal (((2:ℝ)+1)/2)
local instance boundedOperatorFinite : IsFiniteMeasure μ :=
  isFiniteMeasure_restrict.mpr (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
local instance boundedOperatorRowExponent : Fact (1 ≤ r) := ⟨by norm_num⟩

/-- The actual inclusion of the complete L-infinity quotient into the
finite row-pairing exponent. It is linear despite chosen representatives. -/
def infinityToRowLinear : Lp ℝ ∞ μ →ₗ[ℝ] Lp ℝ r μ :=
  aeFunctionLinearMap μ r (fun f : Lp ℝ ∞ μ => (f : E→ℝ))
    (fun f => (Lp.memLp f).mono_exponent le_top)
    (fun f g => Lp.coeFn_add f g) (fun c f => Lp.coeFn_smul c f)

theorem infinityToRowLinear_bound (f : Lp ℝ ∞ μ) :
    ‖infinityToRowLinear D f‖ ≤ (μ univ ^ (1/(r).toReal)).toReal * ‖f‖ := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (show r ≤ (∞:ENNReal) from le_top) (Lp.memLp f).1
  simp only [ENNReal.toReal_top,div_zero,sub_zero] at h
  have hfin : eLpNorm f ∞ μ * μ univ ^ (1/(r).toReal) ≠ (∞:ENNReal) :=
    ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ univ))
  calc
    ‖infinityToRowLinear D f‖ = (eLpNorm f r μ).toReal :=
      aeFunctionLinearMap_norm μ r _ _ _ _ f
    _ ≤ (eLpNorm f ∞ μ * μ univ ^ (1/(r).toReal)).toReal := ENNReal.toReal_mono hfin h
    _ = _ := by rw [ENNReal.toReal_mul,Lp.norm_def]; ring

def infinityToRow : Lp ℝ ∞ μ →L[ℝ] Lp ℝ r μ :=
  (infinityToRowLinear D).mkContinuous (μ univ ^ (1/(r).toReal)).toReal
    (infinityToRowLinear_bound D)

theorem infinityToRow_ae (f : Lp ℝ ∞ μ) :
    (infinityToRow D f : E→ℝ) =ᵐ[μ] f :=
  ((Lp.memLp f).mono_exponent (show r ≤ (∞:ENNReal) from le_top)).coeFn_toLp

variable (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)

/-- The actual L-infinity Green map has values in continuous functions on
the genuine closure, not in a space with an assumed boundary derivative. -/
def boundedGreenOperator : Lp ℝ ∞ μ →L[ℝ] (closure D.region →ᵇ ℝ) :=
  (lpClosedOperator D hg).comp (infinityToRow D)

theorem boundedGreenOperator_apply (f : Lp ℝ ∞ μ) (x : closure D.region) :
    boundedGreenOperator D hg f x=potential D hg f x := by
  rw [boundedGreenOperator,ContinuousLinearMap.comp_apply,lpClosedOperator_apply]
  exact potential_congr D hg (infinityToRow_ae D f) x

theorem boundedGreenOperator_continuous_zero (f : Lp ℝ ∞ μ) :
    Continuous (potential D hg f) ∧
      EqOn (potential D hg f) (fun _=>0) (frontier D.region) := by
  have h := continuous_zero_boundary D hg (by norm_num : (2:ℝ)≤2) (infinityToRow D f)
  have he := funext (potential_congr D hg (infinityToRow_ae D f))
  rwa [he] at h

theorem boundedGreenOperator_poisson (f : Lp ℝ ∞ μ) :
    IsH01Poisson D.region f (potential D hg f) := by
  have h := L2_source_green_isH01 D hg (infinityToRow D f) (infinityToRow_ae D f)
    ((Lp.memLp f).mono_exponent (show (2:ENNReal)≤(∞:ENNReal) from le_top))
  have he := funext (potential_congr D hg (infinityToRow_ae D f))
  rwa [he] at h

/-- Measurable bounded sources have a genuine C1 representative on the
original C2 closure. Interior Newton regularity and the verified rough
boundary representative are applied to the same weak solution. -/
theorem boundedGreenOperator_closed_C1 (f : Lp ℝ ∞ μ) :
    ContDiffOn ℝ 1 (potential D hg f) (closure D.region) := by
  let P := potential D hg f
  have hPc := (boundedGreenOperator_continuous_zero D hg f).1
  have hP := boundedGreenOperator_poisson D hg f
  have hi : ContDiffOn ℝ 1 P D.region := by
    have hh := bounded_source_interior_C1 D hg (infinityToRow D f)
      (infinityToRow_ae D f) (Lp.memLp f)
    have he := funext (potential_congr D hg (infinityToRow_ae D f))
    rwa [he] at hh
  intro x hx
  by_cases hxi : x∈D.region
  · exact ((hi x hxi).contDiffAt (D.isOpen.mem_nhds hxi)).contDiffWithinAt
  · have hxf : x∈frontier D.region := ⟨hx,by simpa only [D.isOpen.interior_eq] using hxi⟩
    obtain ⟨U,hU,hxU,hpatch⟩ := C2GraphBoundaryAt_rough_poisson_patch_C1 D.isOpen (hg x hxf)
    obtain ⟨g,hgc,he⟩ := hpatch ((Lp.memLp f).mono_exponent (show (2:ENNReal)≤(∞:ENNReal) from le_top))
      ((Lp.memLp f).mono_exponent (show (4:ENNReal)≤(∞:ENNReal) from le_top)) hP hPc.continuousOn
    have heq : P =ᶠ[𝓝[closure D.region] x] g := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU)]
        with y hy hyU
      exact (he ⟨hy,hyU⟩).symm
    exact hgc.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq_of_mem heq hx

end PlanarArxiv.GreenOperator
