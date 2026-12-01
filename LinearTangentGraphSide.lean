import LinearTangentGraphDifferential
import LinearRegraphSide
import LinearSmallSlopeCutoff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Filter
open scoped Topology
namespace RadialPower.ProjectedLinear

/-- A tangent rotation genuinely regraphs the original open side, not only
 the boundary curve.  The new actual graph has zero central slope. -/
theorem tangent_C4_side_regraph {ψ : ℝ→ℝ} {c : ℝ} (hψ : ContDiffAt ℝ 4 ψ c) :
    ∃ g : ℝ→ℝ, ContDiffAt ℝ 4 g 0 ∧ g 0=0 ∧ deriv g 0=0 ∧
      ∀ᶠ z in 𝓝 ((0,0):ℝ×ℝ),
        (ψ (c+tangentCos (deriv ψ c)*z.1-tangentSin (deriv ψ c)*z.2)<
          ψ c+tangentSin (deriv ψ c)*z.1+tangentCos (deriv ψ c)*z.2 ↔ g z.1<z.2) := by
  obtain ⟨g,_,hg,_,hg0,hdg0,_,_,_,_,hgraph⟩ := tangent_C4_curve_regraph hψ
  refine ⟨g,hg,hg0,hdg0,?_⟩
  have hs := positive_vertical_derivative_regraph_side
    ((tangentSide_contDiffAt hψ).of_le (by norm_num))
    (tangentSide_vertical_positive hψ) hg.continuousAt hg0 hgraph
  simpa only [tangentSide,sub_pos] using hs

/-- Arbitrary local C4 graphs yield an actual compact C4 small-slope graph
 for the same open side in tangent coordinates.  The prescribed slope
 bound is obtained, rather than supplied as a hypothesis about the result. -/
theorem tangent_C4_compact_small_slope_side {ψ : ℝ→ℝ} {c : ℝ}
    (hψ : ContDiffAt ℝ 4 ψ c) {ε : ℝ} (hε : 0<ε) :
    ∃ χ : ℝ→ℝ, ContDiff ℝ 4 χ ∧ HasCompactSupport χ ∧
      (∀ t, |deriv χ t|≤ε) ∧ χ 0=0 ∧ deriv χ 0=0 ∧
      ∀ᶠ z in 𝓝 ((0,0):ℝ×ℝ),
        (ψ (c+tangentCos (deriv ψ c)*z.1-tangentSin (deriv ψ c)*z.2)<
          ψ c+tangentSin (deriv ψ c)*z.1+tangentCos (deriv ψ c)*z.2 ↔ χ z.1<z.2) := by
  obtain ⟨g,hg,hg0,hdg0,hside⟩ := tangent_C4_side_regraph hψ
  obtain ⟨r,hr,χ,hχ,hcomp,heq,hbound,hχ0,hdχ0⟩ := compact_small_slope_of_C4_germ hg hg0 hdg0 hε
  have he : χ =ᶠ[𝓝 (0:ℝ)] g := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Metric.ball 0 r,Metric.ball_mem_nhds _ hr,heq⟩
  have he2 : ∀ᶠ z in 𝓝 ((0,0):ℝ×ℝ), χ z.1=g z.1 :=
    (continuousAt_fst : ContinuousAt (Prod.fst : ℝ×ℝ→ℝ) (0,0)).tendsto.eventually he
  refine ⟨χ,hχ,hcomp,hbound,hχ0,hdχ0,?_⟩
  filter_upwards [hside,he2] with z hz hez
  simpa only [hez] using hz

end RadialPower.ProjectedLinear
