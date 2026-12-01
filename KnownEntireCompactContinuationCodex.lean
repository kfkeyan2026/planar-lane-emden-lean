import NormalizedBoundaryReflection
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter InnerProductSpace Metric
open scoped Topology
namespace PlanarPDE.KnownEntire
open NormalizedBoundary

private theorem order_on_positive_direction_segment {u:Plane → ℝ}
    (hu:Differentiable ℝ u) {e x y c:Plane} {r d:ℝ}
    (hx:x∈ball c r) (hy:y∈ball c r) (hd:0≤d) (hxy:y-x=d • e)
    (hpos:∀z∈ball c r,0≤fderiv ℝ u z e) : u x≤u y := by
  let l:ℝ → Plane:=AffineMap.lineMap x y
  have hl (t:ℝ) : HasDerivAt l (y-x) t := AffineMap.hasDerivAt_lineMap
  have hder (t:ℝ) : HasDerivAt (u ∘ l) (d*fderiv ℝ u (l t) e) t := by
    have hh:HasDerivAt (u ∘ l) (fderiv ℝ u (l t) (y-x)) t :=
      (hu (l t)).hasFDerivAt.comp_hasDerivAt t (hl t)
    simpa only [hxy,map_smul,smul_eq_mul] using hh
  have hseg (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : l t∈ball c r := by
    exact (convex_ball c r).lineMap_mem hx hy ht
  have hm:=monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) 1)
    ((hu.continuous.comp (continuous_iff_continuousAt.mpr (fun t => (hl t).continuousAt))).continuousOn)
    (fun t _ => (hder t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hder t).deriv]
      exact mul_nonneg hd (hpos (l t) (hseg t (interior_subset ht))))
  simpa only [Function.comp_apply,l,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one]
    using hm (by constructor <;> norm_num) (by constructor <;> norm_num) zero_le_one

/-- Compact uniformization of the genuine local reflection comparison.
This independent author proof uses affine-line monotonicity and the compact
neighborhood theorem; it does not edit or import the Archon candidate. -/
theorem compact_reflection_continuation_codex {u:Plane → ℝ}
    (hu:ContDiff ℝ 2 u) {e:Plane} (he:‖e‖=1) {s:ℝ}
    (hstrict:∀x:Plane,⟪e,x⟫_ℝ<s → u x<u (planeReflection e s x))
    (hderiv:∀x:Plane,⟪e,x⟫_ℝ=s → 0<fderiv ℝ u x e)
    {R:ℝ} (hR:0<R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, s ≤ t → t ≤ s + δ →
      ∀ x : Plane, ‖x‖ ≤ R → ⟪e,x⟫_ℝ ≤ t → u x ≤ u (planeReflection e t x) := by
  have hc:Continuous (fun z:ℝ×Plane => planeReflection e z.1 z.2) := by
    simp only [planeReflection_formula he]
    fun_prop
  have hd:Continuous (fun x:Plane => fderiv ℝ u x e) :=
    (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hloc (x:Plane) : ∀ᶠ z:ℝ×Plane in 𝓝 (s,x),
      ⟪e,z.2⟫_ℝ≤z.1 → u z.2≤u (planeReflection e z.1 z.2) := by
    rcases lt_trichotomy ⟪e,x⟫_ℝ s with hleft|hplane|hright
    · have hlt:∀ᶠ z:ℝ×Plane in 𝓝 (s,x),u z.2<u (planeReflection e z.1 z.2) :=
        (isOpen_lt (hu.continuous.comp continuous_snd) (hu.continuous.comp hc)).mem_nhds
          (hstrict x hleft)
      filter_upwards [hlt] with z hz
      exact fun _ => hz.le
    · obtain ⟨r,hr,hrsub⟩:=Metric.mem_nhds_iff.mp
        ((isOpen_lt continuous_const hd).mem_nhds (hderiv x hplane))
      have hnear:∀ᶠ z:ℝ×Plane in 𝓝 (s,x),z.2∈ball x r :=
        continuous_snd.continuousAt (ball_mem_nhds x hr)
      have hmirror:∀ᶠ z:ℝ×Plane in 𝓝 (s,x),planeReflection e z.1 z.2∈ball x r := by
        have hh:∀ᶠ z:ℝ×Plane in 𝓝 (s,x),
            planeReflection e z.1 z.2∈ball (planeReflection e s x) r :=
          (hc.continuousAt (x:=(s,x))).eventually (ball_mem_nhds (planeReflection e s x) hr)
        simpa only [planeReflection_fixed he hplane] using hh
      filter_upwards [hnear,hmirror] with z hz hz'
      intro hzleft
      apply order_on_positive_direction_segment (hu.differentiable (by norm_num)) hz hz'
        (d:=2*(z.1-⟪e,z.2⟫_ℝ)) (by linarith)
      · rw [planeReflection_formula he,add_sub_cancel_left]
      · intro y hy
        exact (hrsub hy).le
    · have hgt:∀ᶠ z:ℝ×Plane in 𝓝 (s,x),z.1<⟪e,z.2⟫_ℝ :=
        (isOpen_lt continuous_fst (continuous_const.inner continuous_snd)).mem_nhds hright
      filter_upwards [hgt] with z hz
      exact fun hh => False.elim (not_lt_of_ge hh hz)
  have huni:∀ᶠ t in 𝓝 s,∀x∈closedBall (0:Plane) R,
      ⟪e,x⟫_ℝ≤t → u x≤u (planeReflection e t x) :=
    (isCompact_closedBall (0:Plane) R).eventually_forall_of_forall_eventually (fun x _ => hloc x)
  obtain ⟨ε,hε,hεsub⟩:=Metric.mem_nhds_iff.mp huni
  refine ⟨min R (ε/2),lt_min hR (by positivity),fun t hst ht x hx hxt => ?_⟩
  apply hεsub ?_ x (by simpa only [mem_closedBall,dist_zero_right] using hx) hxt
  rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst)]
  have hh:=min_le_right R (ε/2)
  linarith

end PlanarPDE.KnownEntire
