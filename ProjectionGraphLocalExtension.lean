import ProjectionEuclideanGraphTransport
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory InnerProductSpace Function
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionBoundaryGeometry

/-- A finite C4 chart is localized to a genuine global C4 graph function with
bounded actual slope, preserving the original graph on a neighborhood. -/
theorem finite_C4_graph_local_extension {ψ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hψ : ContDiffOn ℝ 4 ψ I) {c : ℝ} (hc : c ∈ I) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ I ∧
      ∃ χ : ℝ → ℝ, ContDiff ℝ 4 χ ∧ EqOn χ ψ (Metric.ball c r) ∧
        ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv χ x| ≤ K := by
  obtain ⟨ε,hε,hεI⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds hc)
  let β : ContDiffBump c := ⟨ε/4,ε/2,by positivity,by linarith⟩
  have hsupp : tsupport β ⊆ I := by
    rw [β.tsupport_eq]
    intro x hx
    apply hεI
    exact lt_of_le_of_lt (show dist x c ≤ ε/2 from hx) (by linarith)
  let χ : ℝ → ℝ := fun x => β x*ψ x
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
  have hχcpt : HasCompactSupport χ := β.hasCompactSupport.mul_right
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hderivcompact := hχcpt.deriv.isCompact_range hχ₁.continuous_deriv_one
  obtain ⟨K,hK⟩ := hderivcompact.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨ε/4,by positivity,?_,χ,hχ,?_,max K 0,le_max_right _ _,?_⟩
  · intro x hx
    exact hεI (lt_trans (show dist x c < ε/4 from hx) (by linarith))
  · intro x hx
    change β x*ψ x=ψ x
    rw [β.one_of_mem_closedBall (Metric.ball_subset_closedBall hx),one_mul]
  · intro x
    have hb : |deriv χ x| ≤ K := by
      simpa only [id_eq,Real.norm_eq_abs] using (hK (deriv χ x) ⟨x,rfl⟩)
    exact hb.trans (le_max_left _ _)

end RadialPower.ProjectionBoundaryGeometry
