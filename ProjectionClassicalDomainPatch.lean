import ProjectionClassicalChartTransport
import ProjectionClassicalPatchGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The true original closed domain in a smaller chart patch corresponds to
the closed upper half-plane; this follows from the open-domain graph identity. -/
theorem chart_closed_domain_iff (T : V ≃ₜ V) {Ω : Set V}
    {c : V} {R : ℝ} (hc : 0 ≤ c 1) (hR : 0 < R)
    (hdom : ∀ x ∈ ball c R, T x ∈ Ω ↔ 0 < x 1)
    {x : V} (hx : x ∈ ball c R) : T x ∈ closure Ω ↔ 0 ≤ x 1 := by
  have hset : ball c R ∩ (T ⁻¹' Ω) = ball c R ∩ {x : V | 0 < x 1} := by
    ext z; exact and_congr_right (fun hz => hdom z hz)
  have hgeom := (halfBall_geometry hc hR).2.2.1
  constructor
  · intro hy
    have hp : x ∈ closure (T ⁻¹' Ω) := by
      rw [← T.preimage_closure]
      exact hy
    have hh := isOpen_ball.inter_closure ⟨hx,hp⟩
    rw [hset,hgeom] at hh
    exact hh.2
  · intro hx1
    have hp : x ∈ closure (T ⁻¹' Ω) := by
      apply closure_mono inter_subset_right (s := ball c R ∩ (T ⁻¹' Ω))
      rw [hset,hgeom]
      exact ⟨ball_subset_closedBall hx,hx1⟩
    rwa [← T.preimage_closure] at hp

/-- A genuine classical half-ball representative returns to the actual
closed-domain patch and its true frontier. Zero values are transported only
after being proved on the flat boundary. -/
theorem classical_original_patch (T : V ≃ₜ V)
    (hT : ContDiff ℝ 2 T) (hTi : ContDiff ℝ 2 T.symm)
    (hm : MeasurePreserving T volume volume)
    {Ω : Set V} (hΩ : IsOpen Ω) {c : V} {r R : ℝ}
    (hc : 0 ≤ c 1) (hr : 0 < r) (hrR : r < R)
    (hdom : ∀ x ∈ ball c R, T x ∈ Ω ↔ 0 < x 1)
    {v P : V → ℝ} (hv : Continuous v)
    (hv2 : ContDiffOn ℝ 2 v (closedBall c r ∩ {x : V | 0 ≤ x 1}))
    (ha : v =ᵐ[volume.restrict (ball c r ∩ UpperHalfPlane)] P ∘ T)
    (hz : EqOn v (fun _ => 0) (closedBall c r ∩ {x : V | x 1 = 0})) :
    Continuous (v ∘ T.symm) ∧
      ContDiffOn ℝ 2 (v ∘ T.symm) (closure Ω ∩ (T '' ball c r)) ∧
      ((v ∘ T.symm) =ᵐ[volume.restrict (Ω ∩ (T '' ball c r))] P) ∧
      EqOn (v ∘ T.symm) (fun _ => 0) (frontier Ω ∩ (T '' ball c r)) ∧
      UniqueDiffOn ℝ (closure Ω ∩ (T '' ball c r)) ∧
      ∀ y ∈ closure Ω ∩ (T '' ball c r),
        fderivWithin ℝ (v ∘ T.symm) (closure Ω ∩ (T '' ball c r)) y =
          (fderivWithin ℝ v (closedBall c r ∩ {x : V | 0 ≤ x 1}) (T.symm y)).comp
            (fderiv ℝ T.symm y) := by
  let S : Set V := closedBall c r ∩ {x : V | 0 ≤ x 1}
  let U := T '' ball c r
  have hu : IsOpen U := T.isOpenMap _ isOpen_ball
  have hg := (halfBall_geometry hc hr).2.2.2
  have hreturn := classical_return_contDiff_and_fderiv T hT hTi hg hv2
  have hsub : closure Ω ∩ U ⊆ T '' S := by
    rintro y ⟨hy,x,hx,rfl⟩
    refine ⟨x,⟨ball_subset_closedBall hx,?_⟩,rfl⟩
    exact (chart_closed_domain_iff T hc (lt_trans hr hrR) hdom
      (ball_subset_ball hrR.le hx)).mp hy
  have he : closure Ω ∩ U = (T '' S) ∩ U := by
    refine Set.Subset.antisymm (fun _ h => ?_) ?_
    · exact ⟨hsub h,h.2⟩
    rintro y ⟨⟨x,hx,rfl⟩,hu⟩
    obtain ⟨z,hz,hez⟩ := hu
    have hzx : z = x := T.injective hez
    subst z
    exact ⟨(chart_closed_domain_iff T hc (lt_trans hr hrR) hdom
      (ball_subset_ball hrR.le hz)).mpr hx.2,⟨x,hz,rfl⟩⟩
  have huniq : UniqueDiffOn ℝ (closure Ω ∩ U) := by
    rw [he]
    exact hreturn.2.1.inter hu
  refine ⟨hv.comp T.symm.continuous,hreturn.1.mono hsub,?_,?_,huniq,?_⟩
  · have hset : T '' (ball c r ∩ UpperHalfPlane) = Ω ∩ U := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨(hdom x (ball_subset_ball hrR.le hx.1)).mpr hx.2,⟨x,hx.1,rfl⟩⟩
      · rintro ⟨hy,x,hx,rfl⟩
        exact ⟨x,⟨hx,(hdom x (ball_subset_ball hrR.le hx)).mp hy⟩,rfl⟩
    rw [← hset]
    exact classical_return_ae T hm ha
  · rintro y ⟨hy,x,hx,rfl⟩
    rw [frontier,hΩ.interior_eq] at hy
    have hx0 : 0 ≤ x 1 := (chart_closed_domain_iff T hc (lt_trans hr hrR) hdom
      (ball_subset_ball hrR.le hx)).mp hy.1
    have hxnot : ¬0 < x 1 := fun h => hy.2 ((hdom x (ball_subset_ball hrR.le hx)).mpr h)
    simpa only [Function.comp_apply,Homeomorph.symm_apply_apply] using
      hz ⟨ball_subset_closedBall hx,le_antisymm (le_of_not_gt hxnot) hx0⟩
  · intro y hy
    have hder := (hreturn.1.differentiableOn (by norm_num) y (hsub hy)).hasFDerivWithinAt.mono hsub
    rw [hreturn.2.2 y (hsub hy)] at hder
    exact hder.fderivWithin (huniq y hy)

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
