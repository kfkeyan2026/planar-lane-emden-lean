import ProjectionGraphSlopeLipschitz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
open RadialPower.ProjectionBoundaryGeometry

/-- A zero tangent of a genuine C4 graph admits a compact C4 extension
 with arbitrarily small global slope.  The cutoff derivative is controlled
 by the actual first-order vanishing of the graph, not discarded. -/
theorem compact_small_slope_of_global_C4 {f : ℝ→ℝ}
    (hf : ContDiff ℝ 4 f) (hf0 : f 0=0) (hdf0 : deriv f 0=0)
    {ε : ℝ} (hε : 0<ε) :
    ∃ r : ℝ, 0<r ∧ ∃ χ : ℝ→ℝ, ContDiff ℝ 4 χ ∧ HasCompactSupport χ ∧
      EqOn χ f (ball 0 r) ∧ (∀ x, |deriv χ x|≤ε) ∧ χ 0=0 ∧ deriv χ 0=0 := by
  let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have hb4 : ContDiff ℝ 4 (fun x : ℝ => b x) := b.contDiff
  obtain ⟨B,hB,hBd,_,_⟩ := compact_C2_graph_slope_control
    (hb4.of_le (by norm_num)) b.hasCompactSupport
  let α := ε/(2*B+1)
  have hden : 0<2*B+1 := by positivity
  have hα : 0<α := div_pos hε hden
  have hdcont : Continuous (deriv f) := (hf.of_le (by norm_num : (1:WithTop ℕ∞)≤4)).continuous_deriv_one
  have hevent : ∀ᶠ x in 𝓝 (0:ℝ), |deriv f x|<α :=
    hdcont.abs.continuousAt.eventually (gt_mem_nhds (by simpa only [hdf0,abs_zero] using hα))
  obtain ⟨δ,hδ,hδb⟩ := Metric.mem_nhds_iff.mp hevent
  let r := δ/4
  have hr : 0<r := by dsimp [r]; positivity
  have hlocal : ∀ x : ℝ, |x|≤2*r → |deriv f x|≤α := by
    intro x hx
    have hxin : x∈ball (0:ℝ) δ := by
      change dist x 0<δ
      rw [Real.dist_eq,sub_zero]
      dsimp [r] at hx
      linarith
    exact (hδb hxin).le
  have hfsmall : ∀ x : ℝ, |x|≤2*r → |f x|≤α*|x| := by
    intro x hx
    have hbder : ∀ y∈closedBall (0:ℝ) (2*r), ‖deriv f y‖≤α := by
      intro y hy
      exact hlocal y (by simpa only [mem_closedBall,Real.dist_eq,sub_zero] using hy)
    have hm := (convex_closedBall (0:ℝ) (2*r)).norm_image_sub_le_of_norm_deriv_le
      (fun y _ => (hf.differentiable (by norm_num)) y) hbder
      (mem_closedBall_self (by positivity : 0≤2*r))
      (show x∈closedBall (0:ℝ) (2*r) from by simpa only [mem_closedBall,Real.dist_eq,sub_zero] using hx)
    simpa only [hf0,sub_zero,Real.norm_eq_abs] using hm
  let χ : ℝ→ℝ := fun x => b (x/r)*f x
  have hχ : ContDiff ℝ 4 χ :=
    (hb4.comp (contDiff_id.div_const r)).mul hf
  have hzero : ∀ x : ℝ, 2*r≤|x| → χ x=0 := by
    intro x hx
    have hh : b (x/r)=0 := b.zero_of_le_dist (by
      change 2≤dist (x/r) 0
      rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hr]
      exact (le_div_iff₀ hr).2 hx)
    simp only [χ,hh,zero_mul]
  have hsupport : tsupport χ ⊆ closedBall (0:ℝ) (2*r) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    rw [mem_closedBall,Real.dist_eq,sub_zero]
    by_contra! h
    exact hx (hzero x h.le)
  have hc : HasCompactSupport χ := (isCompact_closedBall (0:ℝ) (2*r)).of_isClosed_subset
    (isClosed_tsupport χ) hsupport
  have heq : EqOn χ f (ball 0 r) := by
    intro x hx
    have hb : b (x/r)=1 := b.one_of_mem_closedBall (by
      change dist (x/r) 0≤1
      rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hr]
      apply (div_le_one hr).2
      exact le_of_lt (by simpa only [mem_ball,Real.dist_eq,sub_zero] using hx))
    simp only [χ,hb,one_mul]
  have he : χ =ᶠ[𝓝 (0:ℝ)] f := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨ball 0 r,ball_mem_nhds _ hr,heq⟩
  refine ⟨r,hr,χ,hχ,hc,heq,?_,he.self_of_nhds.trans hf0,he.deriv_eq.trans hdf0⟩
  intro x
  by_cases hx : |x|≤2*r
  · have hdc : deriv χ x = (deriv (fun y : ℝ => b y) (x/r)*(1/r))*f x+b (x/r)*deriv f x := by
      exact (((hb4.differentiable (by norm_num)) (x/r)).hasDerivAt.comp x
        ((hasDerivAt_id x).div_const r)).mul
        ((hf.differentiable (by norm_num)) x).hasDerivAt |>.deriv
    rw [hdc]
    calc
      _ ≤ |(deriv (fun y : ℝ => b y) (x/r)*(1/r))*f x|+|b (x/r)*deriv f x| := abs_add_le _ _
      _ = |deriv (fun y : ℝ => b y) (x/r)| *(1/r)*|f x|+|b (x/r)| *|deriv f x| := by
        rw [abs_mul,abs_mul,abs_mul,abs_of_pos (one_div_pos.mpr hr)]
      _ ≤ B*(1/r)*(α*(2*r))+1*α := by
        have hbx : |b (x/r)|≤1 := by rw [abs_of_nonneg b.nonneg]; exact b.le_one
        have hfx := (hfsmall x hx).trans (mul_le_mul_of_nonneg_left hx hα.le)
        gcongr
        · exact hBd (x/r)
        · exact hlocal x hx
      _ = ε := by
        dsimp [α]
        field_simp
  · have hn : x∉tsupport χ := fun h => hx (by
      simpa only [mem_closedBall,Real.dist_eq,sub_zero] using hsupport h)
    have hezero : χ =ᶠ[𝓝 x] (fun _ : ℝ => (0:ℝ)) :=
      notMem_tsupport_iff_eventuallyEq.mp hn
    rw [hezero.deriv_eq,deriv_const,abs_zero]
    exact hε.le

/-- The compact small-slope construction uses only the original finite C4
 germ with zero tangent; no global regularity of the original graph is assumed. -/
theorem compact_small_slope_of_C4_germ {ψ : ℝ→ℝ}
    (hψ : ContDiffAt ℝ 4 ψ 0) (hψ0 : ψ 0=0) (hdψ0 : deriv ψ 0=0)
    {ε : ℝ} (hε : 0<ε) :
    ∃ r : ℝ, 0<r ∧ ∃ χ : ℝ→ℝ, ContDiff ℝ 4 χ ∧ HasCompactSupport χ ∧
      EqOn χ ψ (ball 0 r) ∧ (∀ x, |deriv χ x|≤ε) ∧ χ 0=0 ∧ deriv χ 0=0 := by
  obtain ⟨U,hUn,hψU⟩ := hψ.contDiffOn (le_rfl : (4:WithTop ℕ∞)≤4) (by norm_num)
  obtain ⟨I,hIU,hI,h0I⟩ := _root_.mem_nhds_iff.mp hUn
  obtain ⟨r0,hr0,_,f,hf,_,heq,_⟩ :=
    finite_C4_graph_lipschitz_extension hI (hψU.mono hIU) h0I
  have he : f =ᶠ[𝓝 (0:ℝ)] ψ := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨ball 0 r0,ball_mem_nhds _ hr0,heq⟩
  obtain ⟨r,hr,χ,hχ,hcomp,heqχ,hbound,hχ0,hdχ0⟩ :=
    compact_small_slope_of_global_C4 hf (he.self_of_nhds.trans hψ0)
      (he.deriv_eq.trans hdψ0) hε
  refine ⟨min r r0,lt_min hr hr0,χ,hχ,hcomp,?_,hbound,hχ0,hdχ0⟩
  intro x hx
  exact (heqχ ((ball_subset_ball (min_le_left _ _)) hx)).trans
    (heq ((ball_subset_ball (min_le_right _ _)) hx))

end RadialPower.ProjectedLinear
