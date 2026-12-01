import LinearSmoothCompactLp
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.UnitInterval

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology
namespace RadialPower.ProjectedLinear.SmoothLp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsFiniteMeasureOnCompacts μ]

/-- One smooth compact datum approximates a continuous compact datum at both
exponents. The same uniform approximation and support control are used. -/
theorem continuous_compact_simultaneous_smooth {p q : ℝ≥0∞}
    (hp : p ≠ ⊤) (hq : q ≠ ⊤) {f : X → ℝ} (hfc : HasCompactSupport f)
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : compactSmoothSubmodule X,
      eLpNorm (f-(g:X→ℝ)) p μ ≤ ENNReal.ofReal ε ∧
      eLpNorm (f-(g:X→ℝ)) q μ ≤ ENNReal.ofReal ε := by
  let A : ℝ := (μ (tsupport f) ^ (1/p.toReal)).toReal
  let B : ℝ := (μ (tsupport f) ^ (1/q.toReal)).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  let e : ℝ := ε/(A+B+1)
  have he : 0 < e := div_pos hε (by positivity)
  have hAp : μ (tsupport f) ^ (1/p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hfc.measure_lt_top.ne
  have hBq : μ (tsupport f) ^ (1/q.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hfc.measure_lt_top.ne
  obtain ⟨g,hg,hclose,hs⟩ := hf.exists_contDiff_approx ⊤
    (ε := fun _ => e) (by fun_prop) (fun _ => he)
  refine ⟨⟨g,hfc.mono hs,hg⟩,?_,?_⟩
  · calc
      _ ≤ ENNReal.ofReal e * μ (tsupport f) ^ (1/p.toReal) :=
        eLpNorm_sub_le_of_dist_bdd μ hp hfc.measurableSet he.le
          (fun x => by simpa only [dist_comm] using (hclose x).le)
          (subset_tsupport f) (hs.trans (subset_tsupport f))
      _ = ENNReal.ofReal (e*A) := by rw [← ENNReal.ofReal_toReal hAp, ← ENNReal.ofReal_mul he.le]
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by
        dsimp [e]
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (by positivity : 0 < A+B+1)).mpr
        nlinarith)
  · calc
      _ ≤ ENNReal.ofReal e * μ (tsupport f) ^ (1/q.toReal) :=
        eLpNorm_sub_le_of_dist_bdd μ hq hfc.measurableSet he.le
          (fun x => by simpa only [dist_comm] using (hclose x).le)
          (subset_tsupport f) (hs.trans (subset_tsupport f))
      _ = ENNReal.ofReal (e*B) := by rw [← ENNReal.ofReal_toReal hBq, ← ENNReal.ofReal_mul he.le]
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by
        dsimp [e]
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (by positivity : 0 < A+B+1)).mpr
        nlinarith)

def boundedClip (B : ℝ) (hB : 0 ≤ B) (x : ℝ) : ℝ :=
  Set.projIcc (-B) B (by linarith) x

theorem boundedClip_continuous (B : ℝ) (hB : 0 ≤ B) :
    Continuous (boundedClip B hB) := continuous_subtype_val.comp continuous_projIcc

theorem boundedClip_abs_le (B : ℝ) (hB : 0 ≤ B) (x : ℝ) :
    |boundedClip B hB x| ≤ B := abs_le.mpr (Set.projIcc (-B) B (by linarith) x).property

theorem boundedClip_eq {B : ℝ} (hB : 0 ≤ B) {x : ℝ} (hx : |x| ≤ B) :
    boundedClip B hB x = x := by
  exact congrArg Subtype.val (Set.projIcc_of_mem (by linarith) (abs_le.mp hx))

theorem boundedClip_error_le {B : ℝ} (hB : 0 ≤ B) {f g : ℝ} (hf : |f| ≤ B) :
    |boundedClip B hB g-f| ≤ |g-f| := by
  have h := Set.abs_projIcc_sub_projIcc (a := -B) (b := B) (c := g) (d := f) (by linarith)
  change |boundedClip B hB g-boundedClip B hB f| ≤ |g-f| at h
  rwa [boundedClip_eq hB hf] at h

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem boundedClip_compact {B : ℝ} (hB : 0 ≤ B) {g : X → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (fun x => boundedClip B hB (g x)) := by
  exact hg.comp_left (boundedClip_eq hB (by simpa using hB))

end RadialPower.ProjectedLinear.SmoothLp
