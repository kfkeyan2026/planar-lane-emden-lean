import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
noncomputable section

namespace RadialPower.ProjectionBoundaryGeometry

/-- The first and second derivatives of an actual compact C2 graph give
a bounded slope and a genuine global Lipschitz constant for that slope. -/
theorem compact_C2_graph_slope_control {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ x, |deriv χ x| ≤ K) ∧
      ∃ L : ℝ≥0, LipschitzWith L (deriv χ) := by
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hd₁ : ContDiff ℝ 1 (deriv χ) := hχ.deriv' 
  obtain ⟨K,hK⟩ := (hc.deriv.isCompact_range hχ₁.continuous_deriv_one).exists_bound_of_continuousOn
    continuous_id.continuousOn
  obtain ⟨M,hM⟩ := (hc.deriv.deriv.isCompact_range hd₁.continuous_deriv_one).exists_bound_of_continuousOn
    continuous_id.continuousOn
  refine ⟨max K 0,le_max_right _ _,?_,⟨max M 0,le_max_right _ _⟩,?_⟩
  · intro x
    have hb : |deriv χ x| ≤ K := by
      simpa only [id_eq,Real.norm_eq_abs] using hK (deriv χ x) ⟨x,rfl⟩
    exact hb.trans (le_max_left _ _)
  · apply lipschitzWith_of_nnnorm_deriv_le (hd₁.differentiable one_ne_zero)
    intro x
    change ‖deriv (deriv χ) x‖ ≤ max M 0
    exact (hM (deriv (deriv χ) x) ⟨x,rfl⟩).trans (le_max_left _ _)

/-- A finite C4 local graph has a true compact global C4 extension, whose
bounded and Lipschitz slope follows from compactness and the mean value theorem. -/
theorem finite_C4_graph_lipschitz_extension {ψ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hψ : ContDiffOn ℝ 4 ψ I) {c : ℝ} (hc : c ∈ I) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ I ∧
      ∃ χ : ℝ → ℝ, ContDiff ℝ 4 χ ∧ HasCompactSupport χ ∧
        EqOn χ ψ (Metric.ball c r) ∧
        ∃ K : ℝ, 0 ≤ K ∧ (∀ x, |deriv χ x| ≤ K) ∧
          ∃ L : ℝ≥0, LipschitzWith L (deriv χ) := by
  obtain ⟨ε,hε,hεI⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds hc)
  let β : ContDiffBump c := ⟨ε/4,ε/2,by positivity,by linarith⟩
  have hsupp : tsupport β ⊆ I := by
    rw [β.tsupport_eq]
    intro x hx
    exact hεI (lt_of_le_of_lt (show dist x c ≤ ε/2 from hx) (by linarith))
  let χ : ℝ → ℝ := fun x => β x * ψ x
  have hχ : ContDiff ℝ 4 χ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ I
    · exact β.contDiffAt.mul ((hψ x hx).contDiffAt (hI.mem_nhds hx))
    · have hn : x ∉ tsupport β := fun ht => hx (hsupp ht)
      have hz : (β : ℝ → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
      have he : χ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hz] with y hy
        simp only [χ,hy,Pi.zero_apply,zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hcompact : HasCompactSupport χ := β.hasCompactSupport.mul_right
  refine ⟨ε/4,by positivity,?_,χ,hχ,hcompact,?_,?_⟩
  · intro x hx
    exact hεI (lt_trans (show dist x c < ε/4 from hx) (by linarith))
  · intro x hx
    change β x * ψ x = ψ x
    rw [β.one_of_mem_closedBall (Metric.ball_subset_closedBall hx),one_mul]
  · exact compact_C2_graph_slope_control (hχ.of_le (by norm_num)) hcompact

#print axioms compact_C2_graph_slope_control
#print axioms finite_C4_graph_lipschitz_extension

end RadialPower.ProjectionBoundaryGeometry
