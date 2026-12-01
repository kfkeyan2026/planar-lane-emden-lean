import PaperC2PoissonC1Patch
import PaperClassicalH01

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open scoped Topology ENNReal ContDiff
namespace PlanarArxiv.BoundaryRegularity
local notation "E" => PlanarPDE.Plane

/-- Actual local ambient C1 representatives at the original C2 boundary,
together with the interior regularity of the same function, give C1 on the
literal closed domain. No compactness or pre-assumed closed C1 is used. -/
theorem rough_poisson_closed_C1 {Ω : Set E} (hΩ : IsOpen Ω)
    (hg : ∀ x ∈ frontier Ω, NormalizedBoundary.C2GraphBoundaryAt Ω x)
    {f P : E → ℝ} (hf₂ : MemLp f 2 (volume.restrict Ω))
    (hf₄ : MemLp f 4 (volume.restrict Ω))
    (hP : RadialPower.ProjectionWeak.IsH01Poisson Ω f P)
    (hc : ContinuousOn P (closure Ω))
    (hi : ∀ x ∈ Ω, ContDiffAt ℝ 2 P x) :
    ContDiffOn ℝ 1 P (closure Ω) := by
  intro x hx
  by_cases hxi : x ∈ Ω
  · exact ((hi x hxi).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).contDiffWithinAt
  · have hxf : x ∈ frontier Ω := ⟨hx,by simpa only [hΩ.interior_eq] using hxi⟩
    obtain ⟨U,hU,hxU,hpatch⟩ :=
      RadialPower.ProjectedLinear.C2GraphBoundaryAt_rough_poisson_patch_C1 hΩ (hg x hxf)
    obtain ⟨g,hgC1,he⟩ := hpatch hf₂ hf₄ hP hc
    have heq : P =ᶠ[𝓝[closure Ω] x] g := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU)]
        with y hy hyU
      exact (he ⟨hy,hyU⟩).symm
    exact hgC1.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq_of_mem heq hx

/-- The original positive real exponents and original C2 boundary suffice for
both solution components to be genuinely C1 on the closed domain. The H01
equation and finite source norms are derived from the actual classical system. -/
theorem solution_closed_C1 (D : Domain)
    (hg : ∀ x ∈ frontier D.region, NormalizedBoundary.C2GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (Z : Solution D p q) :
    ContDiffOn ℝ 1 Z.u (closure D.region) ∧ ContDiffOn ℝ 1 Z.v (closure D.region) := by
  have hfv : ContinuousOn (fun x => (Z.v x)^p) (closure D.region) :=
    Z.continuous_v.rpow_const (fun _ _ => Or.inr hp.le)
  have hfu : ContinuousOn (fun x => (Z.u x)^q) (closure D.region) :=
    Z.continuous_u.rpow_const (fun _ _ => Or.inr hq.le)
  have hweak := ClassicalH01.solution_isH01Poisson D hp hq Z
  constructor
  · exact rough_poisson_closed_C1 D.isOpen hg
      (ClassicalH01.continuous_closed_memLp D hfv 2)
      (ClassicalH01.continuous_closed_memLp D hfv 4)
      hweak.1 Z.continuous_u Z.smooth_u
  · exact rough_poisson_closed_C1 D.isOpen hg
      (ClassicalH01.continuous_closed_memLp D hfu 2)
      (ClassicalH01.continuous_closed_memLp D hfu 4)
      hweak.2 Z.continuous_v Z.smooth_v

end PlanarArxiv.BoundaryRegularity
