import SignedGreenInterpolationGeometry
import ProjectionClassicalUniqueDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actualC2HolderBound_subset {S W : Set E} {f : E → ℝ} {β H : ℝ}
    (hsub : S ⊆ W) (hS : UniqueDiffOn ℝ S) (hW : UniqueDiffOn ℝ W)
    (hf : ActualC2HolderBound β W f H) : ActualC2HolderBound β S f H := by
  have hD (x : E) (hx : x ∈ S) : fderivWithin ℝ f S x = fderivWithin ℝ f W x :=
    fderivWithin_subset hsub (hS x hx) (hf.1.differentiableOn (by norm_num) x (hsub hx))
  have hJ (x : E) (hx : x ∈ S) :
      iteratedFDerivWithin ℝ 2 f S x = iteratedFDerivWithin ℝ 2 f W x :=
    iteratedFDerivWithin_subset hsub hS hW hf.1 hx
  refine ⟨hf.1.mono hsub,?_,?_⟩
  · intro x hx
    rw [hD x hx,hJ x hx]
    exact hf.2.1 x (hsub hx)
  · intro x hx y hy
    rw [hD x hx,hD y hy,hJ x hx,hJ y hy]
    exact hf.2.2 x (hsub hx) y (hsub hy)

theorem original_domain_local_interpolation {Ω : Set E}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) {x : E} (hx : x ∈ closure Ω) :
    ∃ U : Set E, ∃ C τ : ℝ, 0 < C ∧ 0 < τ ∧ IsOpen U ∧ x ∈ U ∧
      ∀ (f : E → ℝ) (A H : ℝ), 0 ≤ A → 0 ≤ H →
        ActualC2HolderBound β (closure Ω) f H →
        (∀ y ∈ closure Ω, |f y| ≤ A) →
        ∀ t : ℝ, 0 < t → t ≤ τ → ∀ y ∈ closure Ω ∩ U,
          ‖fderivWithin ℝ f (closure Ω) y‖ ≤ C*(A/t+H*(2*t)^β*t) := by
  have huniq := finite_C4_uniqueDiffOn_closure hΩ hΩb hgraph
  by_cases hxi : x ∈ Ω
  · obtain ⟨r,hr,hrΩ⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hxi)
    refine ⟨ball x (r/2),8,r/8,by norm_num,by positivity,isOpen_ball,
      mem_ball_self (half_pos hr),?_⟩
    intro f A H hA hH hf hval t ht htr y hy
    have hdir (i : Fin 2) :
        ‖fderivWithin ℝ f (closure Ω) y (EuclideanSpace.single i 1)‖ ≤
          4*A/t+4*H*(2*t)^β*t := by
      have hseg : ∀ s ∈ Icc (0 : ℝ) (2*t), y+s • EuclideanSpace.single i 1 ∈ closure Ω := by
        intro s hs
        apply subset_closure (hrΩ ?_)
        rw [mem_ball]
        have hd := dist_triangle (y+s • EuclideanSpace.single i 1) y x
        have he : dist (y+s • EuclideanSpace.single i 1) y = s := by
          simp [dist_eq_norm,norm_smul,abs_of_nonneg hs.1]
        rw [he] at hd
        have hyx := mem_ball.mp hy.2
        linarith [hs.2]
      simpa only [Real.norm_eq_abs] using
        directional_holder_interpolation huniq hf.1 ht hA hH hβ
          (by simp : ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1) hseg hval
          (fun z hz w hw => (hf.2.2 z hz w hw).2.2)
    exact (plane_linear_norm_le_coordinate_bound _ (by positivity) hdir).trans_eq (by ring)
  · have hxb : x ∈ frontier Ω := by rw [frontier,hΩ.interior_eq]; exact ⟨hx,hxi⟩
    obtain ⟨T,c,r,hT,hTi,hc,hr,hTc,_hcompact,_hconv,hS,_hpoint,hsub,hnhds⟩ :=
      finite_C4_boundary_interpolation_chart (hgraph x hxb) isOpen_univ (mem_univ x)
    let S := T '' (closedBall c r ∩ {z : E | 0 ≤ z 1})
    have hSW : S ⊆ closure Ω := fun z hz => (hsub hz).1
    have hSU : UniqueDiffOn ℝ S := diffeomorph_uniqueDiffOn_image T
      (hT.differentiable (by norm_num)) (hTi.differentiable (by norm_num)) hS
    obtain ⟨C,hC,hCb⟩ := chart_halfBall_holder_interpolation T hT hTi (by rw [hc]) hr hβ hβ1
    obtain ⟨U,hU,hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnhds
    obtain ⟨V,hVU,hV,hxV⟩ := _root_.mem_nhds_iff.mp hU
    refine ⟨V,C,r/4,hC,by positivity,hV,hxV,?_⟩
    intro f A H hA hH hf hval t ht htr y hy
    have hyS : y ∈ T '' (closedBall c (r/2) ∩ {z : E | 0 ≤ z 1}) :=
      hUs ⟨hVU hy.2,hy.1⟩
    have hyS' : y ∈ S := by
      obtain ⟨z,hz,rfl⟩ := hyS
      exact ⟨z,⟨closedBall_subset_closedBall (by linarith : r/2 ≤ r) hz.1,hz.2⟩,rfl⟩
    have hh := hCb f A H hA hH (actualC2HolderBound_subset hSW hSU huniq hf)
      (fun z hz => hval z (hSW hz)) t ht (by linarith) y hyS
    have he := fderivWithin_subset hSW (hSU y hyS')
      (hf.1.differentiableOn (by norm_num) y hy.1)
    rw [he] at hh
    exact hh

end RadialPower.SignedGreen
