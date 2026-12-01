import PaperBoundaryGradientGraph
import LinearGraphW12
import Mathlib.Geometry.Manifold.Instances.Real

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Metric InnerProductSpace
open RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open scoped Topology
namespace PlanarArxiv.BoundaryBarrier
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem C2_small_slope_rigid_side {Ω : Set E} {a : E}
    (ha : PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt Ω a) :
    ∃ (e : E ≃ₗᵢ[ℝ] E) (χ : ℝ → ℝ), ContDiff ℝ 2 χ ∧
      χ 0=0 ∧ (∀ t, |deriv χ t| ≤ 1) ∧
      ∃ R : ℝ, 0 < R ∧ ∀ y ∈ ball (0 : E) R,
        Rigid.chart e a y ∈ Ω ↔ 0 < graphHeight χ y := by
  obtain ⟨e,χ,hχ,_,hs,h0,_,_,R,hR,hside⟩ :=
    PlanarArxiv.BoundaryGeometry.finite_C2_small_slope_chart ha (by norm_num : (0:ℝ) < 1)
  have hF : Continuous (euclideanGraphFlatten χ) := (euclideanGraphFlatten_contDiff hχ).continuous
  have hF0 : euclideanGraphFlatten χ (0:E)=0 := by
    ext i
    fin_cases i
    · rfl
    · change 0-χ 0=0
      rw [h0,sub_self]
  have hn : ∀ᶠ y in 𝓝 (0 : E), euclideanGraphFlatten χ y ∈ ball (0 : E) R := by
    have ht : Tendsto (euclideanGraphFlatten χ) (𝓝 (0:E)) (𝓝 (0:E)) := by
      simpa only [hF0] using (hF.continuousAt (x := (0:E))).tendsto
    exact ht.eventually (isOpen_ball.mem_nhds (mem_ball_self hR))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨e,χ,hχ,h0,hs,r,hr,?_⟩
  intro y hy
  have hh := hside _ (hball hy)
  change Rigid.chart e a (euclideanGraphLift χ (euclideanGraphFlatten χ y)) ∈ Ω ↔
    0 < (euclideanGraphFlatten χ y) 1 at hh
  rw [(euclideanGraphLift_inverse χ).2] at hh
  exact hh

theorem graphHeight_closure {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) :
    closure {y : E | 0 < graphHeight χ y} = {y : E | 0 ≤ graphHeight χ y} := by
  let G := w12GraphHomeomorph (hχ.of_le (by norm_num))
  have he : {y : E | 0 < graphHeight χ y}=G.symm ⁻¹' {y : E | 0 < y 1} := rfl
  rw [he,←G.symm.preimage_closure,closure_open_halfSpace]
  rfl

theorem rigid_chart_dist (e : E ≃ₗᵢ[ℝ] E) (a y : E) : dist (Rigid.chart e a y) a=‖y‖ := by
  simp only [Rigid.chart_apply,dist_eq_norm,add_sub_cancel_right,e.norm_map]

theorem rigid_chart_laplacian (e : E ≃ₗᵢ[ℝ] E) (a : E) (u : E → ℝ) (y : E) :
    Laplacian.laplacian (u ∘ Rigid.chart e a) y=Laplacian.laplacian u (Rigid.chart e a y) := by
  have hh := e.laplacian_comp (fun w => u (w+a)) y
  have ht := PlaneLiouville.laplacian_translate u (-a) (e y)
  exact hh.trans (by simpa only [sub_neg_eq_add,Rigid.chart_apply] using ht)

theorem rigid_chart_fderiv_norm (e : E ≃ₗᵢ[ℝ] E) (a : E) {u : E → ℝ} {y : E}
    (hu : DifferentiableAt ℝ u (Rigid.chart e a y)) :
    ‖fderiv ℝ (u ∘ Rigid.chart e a) y‖=‖fderiv ℝ u (Rigid.chart e a y)‖ := by
  rw [(hu.hasFDerivAt.comp y (Rigid.chart_hasFDerivAt e a y)).fderiv]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ e

/-- The manuscript's literal C2 boundary charts imply local gradient stability
up to arbitrarily small boundary distance, with constants independent of the
solution and the value/source error. -/
theorem original_C2_local_boundary_gradient {Ω : Set E} (hΩ : IsOpen Ω) {a : E}
    (ha : PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt Ω a)
    {Rout : ℝ} (hRout : 0 < Rout) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ Rout ∧ 0 < C ∧ ∀ (u : E → ℝ) (ε : ℝ), 0 ≤ ε →
      ContinuousOn u (closure Ω ∩ ball a Rout) →
      (∀ y ∈ Ω ∩ ball a Rout, ContDiffAt ℝ 2 u y) →
      (∀ y ∈ Ω ∩ ball a Rout, |Laplacian.laplacian u y| ≤ ε) →
      (∀ y ∈ closure Ω ∩ ball a Rout, |u y| ≤ ε) →
      (∀ y ∈ frontier Ω ∩ ball a Rout, u y=0) →
      ∀ x ∈ Ω ∩ ball a r, ‖fderiv ℝ u x‖ ≤ C*ε := by
  obtain ⟨e,χ,hχ,hχ0,hslope,R,hR,hside⟩ := C2_small_slope_rigid_side ha
  let R₀ := min R (Rout/2)
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  have hR₀R : R₀ ≤ R := min_le_left _ _
  have hR₀out : R₀ < Rout := (min_le_right _ _).trans_lt (by linarith)
  let T := Rigid.chart e a
  let V : Set E := {y : E | 0 < graphHeight χ y} ∩ ball (0 : E) R₀
  have hmap : MapsTo T V Ω := by
    intro y hy
    exact (hside y (ball_subset_ball hR₀R hy.2)).mpr hy.1
  have hmapcl := hmap.closure T.continuous
  have hcldist (y : E) (hy : y ∈ closure V) : T y ∈ ball a Rout := by
    have hh := closure_mono (show V ⊆ ball (0 : E) R₀ from inter_subset_right) hy
    rw [closure_ball (0:E) hR₀.ne'] at hh
    change dist (T y) a < Rout
    rw [rigid_chart_dist]
    exact (show ‖y‖ ≤ R₀ by simpa only [mem_closedBall,dist_zero_right] using hh).trans_lt hR₀out
  have hgraphfront (y : E) (hy : y ∈ ball (0 : E) R₀) (hz : graphHeight χ y=0) :
      T y ∈ frontier Ω := by
    have hclosure : y ∈ closure {y : E | 0 < graphHeight χ y} := by
      rw [graphHeight_closure hχ]
      exact le_of_eq hz.symm
    have hV : y ∈ closure V := by
      have hh := isOpen_ball.inter_closure ⟨hy,hclosure⟩
      simpa only [V,inter_comm] using hh
    refine ⟨hmapcl hV,?_⟩
    rw [hΩ.interior_eq]
    intro hmem
    have hp := (hside y (ball_subset_ball hR₀R hy)).mp hmem
    rw [hz] at hp
    exact lt_irrefl _ hp
  obtain ⟨r,C,hr,hrR,hC,hest⟩ := C2_graph_uniform_boundary_gradient hχ hχ0 hslope hR₀
  refine ⟨r,C,hr,hrR.trans hR₀out.le,hC,?_⟩
  intro u ε hε hu hu2 hΔ hvalue hzero x hx
  have hlocal := hest (u ∘ T) ε hε
    (hu.comp T.continuous.continuousOn (fun y hy => ⟨hmapcl hy,hcldist y hy⟩))
    (fun y hy => (hu2 (T y) ⟨hmap hy,hcldist y (subset_closure hy)⟩).comp y
      (Rigid.chart_contDiff e a).contDiffAt)
    (by
      intro y hy
      rw [rigid_chart_laplacian]
      exact hΔ (T y) ⟨hmap hy,hcldist y (subset_closure hy)⟩)
    (fun y hy => hvalue (T y) ⟨hmapcl hy,hcldist y hy⟩)
    (by
      intro y hy hz
      apply hzero (T y)
      refine ⟨hgraphfront y hy hz,?_⟩
      change dist (T y) a < Rout
      rw [rigid_chart_dist]
      exact (show ‖y‖ < R₀ by simpa only [mem_ball,dist_zero_right] using hy).trans hR₀out)
  let y := T.symm x
  have hTy : T y=x := T.apply_symm_apply x
  have hynorm : ‖y‖ < r := by
    have hh := rigid_chart_dist e a y
    change dist (T y) a=‖y‖ at hh
    rw [hTy] at hh
    exact hh ▸ hx.2
  have hyball : y ∈ ball (0 : E) r := by simpa only [mem_ball,dist_zero_right] using hynorm
  have hypos : 0 < graphHeight χ y :=
    (hside y (ball_subset_ball (hrR.trans hR₀R) hyball)).mp (hTy.symm ▸ hx.1)
  have hh := hlocal y ⟨hypos,hyball⟩
  have hxout : x ∈ Ω ∩ ball a Rout := ⟨hx.1,ball_subset_ball (hrR.trans hR₀out.le) hx.2⟩
  have hd := rigid_chart_fderiv_norm e a ((hu2 (T y) (hTy.symm ▸ hxout)).differentiableAt (by norm_num))
  rw [hd,hTy] at hh
  exact hh

end PlanarArxiv.BoundaryBarrier
