import ProjectionClassicalInterior
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.WithLp

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- The same continuous weak gradient is the genuine within-derivative on
the entire convex closure, including its boundary. -/
theorem hasFDerivWithinAt_closure_of_continuous_weak_partials
    {u : V → ℝ} {G : V → V} {Ω : Set V} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω)
    (hu : Continuous u) (hG : Continuous G)
    (hweak : ∀ j, DeGiorgi.HasWeakPartialDeriv j (fun x => G x j) u Ω)
    (x : V) : HasFDerivWithinAt u (innerSL ℝ (G x)) (closure Ω) x := by
  have hd (y : V) (hy : y ∈ Ω) := hasFDerivAt_of_continuous_weak_partials hΩ hu hG hweak hy
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) hconv hΩ
    (fun _ _ => hu.continuousWithinAt)
  have ht : Tendsto (fun y => innerSL ℝ (G y)) (𝓝[Ω] x) (𝓝 (innerSL ℝ (G x))) :=
    ((innerSL ℝ).continuous.comp hG).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hd y hy).fderiv.symm

theorem contDiffOn_one_closure_of_continuous_weak_partials
    {u : V → ℝ} {G : V → V} {Ω : Set V} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω)
    (hu : Continuous u) (hG : Continuous G)
    (hweak : ∀ j, DeGiorgi.HasWeakPartialDeriv j (fun x => G x j) u Ω) :
    ContDiffOn ℝ 1 u (closure Ω) := by
  rw [show (1 : ℕ∞ω) = 0+1 by rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt (by norm_num)]
  intro x hx
  refine ⟨closure Ω,?_,by simp,fun y => innerSL ℝ (G y),?_,?_⟩
  · simpa only [insert_eq_of_mem hx] using (self_mem_nhdsWithin : closure Ω ∈ 𝓝[closure Ω] x)
  · intro y _
    exact hasFDerivWithinAt_closure_of_continuous_weak_partials hΩ hconv hu hG hweak y
  · rw [contDiffOn_zero]
    exact ((innerSL ℝ).continuous.comp hG).continuousOn

/-- Continuous representatives of the weak gradient and its actual weak
derivatives provide C2 regularity of the same function on the closed domain.
Both first and second derivative identities hold at boundary points. -/
theorem contDiffOn_two_closure_of_continuous_weak_jets
    {u : V → ℝ} {G : V → V} {H : Fin d → V → V} {Ω : Set V}
    (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω)
    (hu : Continuous u) (hG : Continuous G) (hH : ∀ i, Continuous (H i))
    (hweak : ∀ j, DeGiorgi.HasWeakPartialDeriv j (fun x => G x j) u Ω)
    (hweak2 : ∀ i j, DeGiorgi.HasWeakPartialDeriv j (fun x => H i x j) (fun x => G x i) Ω) :
    ContDiffOn ℝ 2 u (closure Ω) ∧
    (∀ x, HasFDerivWithinAt u (innerSL ℝ (G x)) (closure Ω) x) ∧
    (∀ i x, HasFDerivWithinAt (fun y => G y i) (innerSL ℝ (H i x)) (closure Ω) x) := by
  have hrow (i : Fin d) : ContDiffOn ℝ 1 (fun x => G x i) (closure Ω) :=
    contDiffOn_one_closure_of_continuous_weak_partials hΩ hconv
      ((PiLp.continuous_apply 2 _ i).comp hG) (hH i) (hweak2 i)
  have hGc1 : ContDiffOn ℝ 1 G (closure Ω) := (contDiffOn_piLp 2).mpr hrow
  refine ⟨?_,hasFDerivWithinAt_closure_of_continuous_weak_partials hΩ hconv hu hG hweak,?_⟩
  · rw [show (2 : ℕ∞ω) = 1+1 by norm_num,
      contDiffOn_succ_iff_hasFDerivWithinAt (by norm_num)]
    intro x hx
    refine ⟨closure Ω,?_,by simp,fun y => innerSL ℝ (G y),?_,?_⟩
    · simpa only [insert_eq_of_mem hx] using (self_mem_nhdsWithin : closure Ω ∈ 𝓝[closure Ω] x)
    · intro y _
      exact hasFDerivWithinAt_closure_of_continuous_weak_partials hΩ hconv hu hG hweak y
    · exact (innerSL ℝ).contDiff.comp_contDiffOn hGc1
  · intro i
    exact hasFDerivWithinAt_closure_of_continuous_weak_partials hΩ hconv
      ((PiLp.continuous_apply 2 _ i).comp hG) (hH i) (hweak2 i)

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
