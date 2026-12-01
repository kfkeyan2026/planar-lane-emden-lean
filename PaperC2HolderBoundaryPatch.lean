import PaperC2HolderOriginalGraph
import SharpComplexRealHolder
import SharpConvexHessianHolder
import PaperC2HolderReturn
import PaperC2HolderInverseChart
import ProjectionRigidPoisson
import ProjectionRigidBoundary

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

noncomputable section

namespace PlanarArxiv.SchauderBridge
open RadialPower RadialPower.SharpSchauder
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry

open ProjectedLinear SignedGreen ProjectionWeak
open ProjectionBoundaryGeometry ProjectionBoundaryRegularity
open ProjectionBoundaryRegularity.ClassicalBridge
open DifferentialGeometry.Analysis
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal ENNReal

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

theorem original_poisson_C2Holder_boundary_patch {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hUD : UniqueDiffOn ℝ (closure Ω))
    {α : ℝ≥0} {x : E} (hx : C2alphaGraphBoundaryAt α Ω x) (hα : 0 < α) (hα1 : α < 1) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      UniqueDiffOn ℝ (closure Ω ∩ U) ∧
      ∀ {f P : E → ℝ},
        Continuous f →
        ContDiffOn ℝ 1 P (closure Ω) →
        IsH01Poisson Ω f P →
        EqOn P (fun _ => 0) (frontier Ω) →
        ∀ {Kf : ℝ≥0}, HolderOnWith Kf α f (closure Ω) →
          ∃ A : ℝ, 0 < A ∧
            ActualC2HolderBound (α : ℝ) (closure Ω ∩ U) P A := by
  obtain ⟨δ, hδ, _, hsmall⟩ :=
    original_poisson_small_C2Holder_graph_holder hα hα1
  obtain ⟨e, χ, hχ2, hcompact, hslope, _, hdχ0, hT0, R, hR, Kchi, hχH, hdomclosed⟩ :=
    finite_C2alpha_small_slope_closed_chart hα hα1.le hx hδ
  have hdom : ∀ z ∈ ball (0:E) R,
      orientedGraphChart e x (hχ2.of_le (by norm_num)) z ∈ Ω ↔ z ∈ HP :=
    fun z hz => hdomclosed z (ball_subset_closedBall hz)

  let hχ1 : ContDiff ℝ 1 χ := hχ2.of_le (by norm_num)
  let T : E ≃ₜ E := orientedGraphChart e x hχ1
  let F : E ≃ₜ E := Rigid.chart e x
  let Ωr : Set E := F ⁻¹' Ω

  have hTzero : T 0 = x := hT0
  have hΩr : IsOpen Ωr := hΩ.preimage F.continuous
  have hbr : Bornology.IsBounded Ωr :=
    Rigid.chart_preimage_bounded e x hb

  have hclosure : F ⁻¹' closure Ω = closure Ωr :=
    F.preimage_closure Ω
  have himage : F.symm '' closure Ω = closure Ωr := by
    rw [← hclosure]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change F (F.symm z) ∈ closure Ω
      simpa only [F.apply_symm_apply] using hz
    · intro hy
      exact ⟨F y, hy, F.symm_apply_apply y⟩
  have hUDr : UniqueDiffOn ℝ (closure Ωr) := by
    rw [← himage]
    apply diffeomorph_uniqueDiffOn_image F.symm
    · exact (Rigid.chart_symm_contDiff e x (n := 1)).differentiable
        (by norm_num)
    · exact (Rigid.chart_contDiff e x (n := 1)).differentiable
        (by norm_num)
    · exact hUD

  have hdomr : ∀ z ∈ ball (0 : E) R,
      z ∈ euclideanGraphLift χ ⁻¹' Ωr ↔ z ∈ HP := by
    intro z hz
    exact hdom z hz

  obtain ⟨s, hs, _, hsolve⟩ :=
    hsmall hΩr hbr hUDr (hχ2.of_le (by norm_num))
      hcompact hdχ0 hslope hR hdomr hχH

  let s₁ : ℝ := min s R
  let r : ℝ := s₁ / 2
  have hs₁ : 0 < s₁ := lt_min hs hR
  have hs₁s : s₁ ≤ s := min_le_left s R
  have hs₁R : s₁ ≤ R := min_le_right s R
  have hr : 0 < r := by
    dsimp only [r]
    linarith
  have hrR : r < R := by
    dsimp only [r]
    linarith

  have hT : ContDiff ℝ 2 T := (orientedGraphChart_contDiff e x hχ2).1
  have hTi : ContDiff ℝ 2 T.symm := (orientedGraphChart_contDiff e x hχ2).2
  obtain ⟨KH,hKH⟩ := orientedGraphChart_inverse_hessian_holder e x hχ2 hχH
    (show closedBall (0:E) r ∩ {z:E | 0 ≤ z 1} ⊆ closedBall (0:E) R from
      fun _ hz => closedBall_subset_closedBall hrR.le hz.1)
  have hdomT : ∀ z ∈ ball (0 : E) R,
      T z ∈ Ω ↔ 0 < z 1 := by
    intro z hz
    exact hdom z hz
  have hαr : 0 ≤ (α : ℝ) := by
    exact_mod_cast (le_of_lt hα)
  have hαr1 : (α : ℝ) ≤ 1 := by
    exact_mod_cast hα1.le

  obtain ⟨hUDpatch, C, hCpos, hreturn⟩ :=
    actual_domain_patch_return_uniform_C2Holder T hT hTi
      (c := (0 : E)) (by simp) hr hrR hdomT hα hα1.le hKH

  let U : Set E := T '' ball (0 : E) r
  have hU : IsOpen U := T.isOpenMap _ isOpen_ball
  have hxU : x ∈ U := by
    refine ⟨0, ?_, hTzero⟩
    simpa only [mem_ball, dist_self] using hr
  refine ⟨U, hU, hxU, hUDpatch, ?_⟩

  intro f P hf hPC hPoisson hboundary Kf hHolder

  have hfr : Continuous (f ∘ F) := hf.comp F.continuous
  have hmaps : MapsTo F (closure Ωr) (closure Ω) := by
    intro z hz
    have hz' : z ∈ F ⁻¹' closure Ω := by
      rw [hclosure]
      exact hz
    exact hz'
  have hPCr : ContDiffOn ℝ 1 (P ∘ F) (closure Ωr) :=
    hPC.comp (Rigid.chart_contDiff e x).contDiffOn hmaps
  have hPoissonr : IsH01Poisson Ωr (f ∘ F) (P ∘ F) :=
    Rigid.isH01Poisson_comp_chart e x hΩ hPoisson
  have hboundaryr :
      EqOn (P ∘ F) (fun _ => 0) (frontier Ωr) := by
    intro z hz
    have hz' : z ∈ F ⁻¹' frontier Ω := by
      rw [F.preimage_frontier Ω]
      exact hz
    exact hboundary hz'
  have hHolderr : HolderOnWith Kf α (f ∘ F) (closure Ωr) := by
    intro y hy z hz
    have hh :
        edist (f (F y)) (f (F z)) ≤
          (Kf : ℝ≥0∞) * edist (F y) (F z) ^ (α : ℝ) := by
      apply hHolder
      · exact hmaps hy
      · exact hmaps hz
    simpa only [Function.comp_apply, F, Rigid.chart_apply,
      edist_add_right, e.isometry.edist_eq] using hh

  obtain ⟨M, hM, hComplexC, hComplexB, hComplexH⟩ :=
    hsolve hfr hPCr hPoissonr hboundaryr hHolderr

  have hsub : flatHalfDisk s₁ ⊆ flatHalfDisk s := by
    intro z hz
    exact ⟨hz.1.trans hs₁s, hz.2⟩

  have hComplexC₁ :
      ∀ z ∈ flatHalfDisk s₁,
        ContDiffWithinAt ℝ 2
          (((P ∘ F) ∘ euclideanGraphLift χ) ∘ planeComplex.symm)
          {z : ℂ | 0 ≤ z.im} z := by
    intro z hz
    exact hComplexC z (hsub hz)
  have hComplexB₁ :
      ∀ z ∈ flatHalfDisk s₁,
        |(((P ∘ F) ∘ euclideanGraphLift χ) ∘ planeComplex.symm) z| +
          ‖fderivWithin ℝ
            (((P ∘ F) ∘ euclideanGraphLift χ) ∘ planeComplex.symm)
            {z : ℂ | 0 ≤ z.im} z‖ +
          ‖iteratedFDerivWithin ℝ 2
            (((P ∘ F) ∘ euclideanGraphLift χ) ∘ planeComplex.symm)
            {z : ℂ | 0 ≤ z.im} z‖ ≤ M := by
    intro z hz
    exact hComplexB z (hsub hz)
  have hComplexH₁ :
      ∀ z ∈ flatHalfDisk s₁, ∀ w ∈ flatHalfDisk s₁,
        ‖iteratedFDerivWithin ℝ 2
            (((P ∘ F) ∘ euclideanGraphLift χ) ∘ planeComplex.symm)
            {z : ℂ | 0 ≤ z.im} z -
          iteratedFDerivWithin ℝ 2
            (((P ∘ F) ∘ euclideanGraphLift χ) ∘ planeComplex.symm)
            {z : ℂ | 0 ≤ z.im} w‖ ≤
          M * ‖z - w‖ ^ (α : ℝ) := by
    intro z hz w hw
    exact hComplexH z (hsub hz) w (hsub hw)

  let K : Set E := closedBall (0 : E) r ∩ {z : E | 0 ≤ z 1}
  have hfun :
      ((((P ∘ F) ∘ euclideanGraphLift χ) ∘ planeComplex.symm) ∘
        planeComplex) = P ∘ T := by
    funext z
    change
      P (F (euclideanGraphLift χ (planeComplex.symm (planeComplex z)))) =
        P (T z)
    simp only [planeComplex.symm_apply_apply]
    rfl

  have hjets :=
    complex_halfDisk_real_jets (α := (α : ℝ)) hs₁
      hComplexC₁ hComplexB₁ hComplexH₁
  rw [hfun] at hjets
  change
    ContDiffOn ℝ 2 (P ∘ T) K ∧
      (∀ z ∈ K, ∀ n : ℕ, n ≤ 2 →
        ‖iteratedFDerivWithin ℝ n (P ∘ T) K z‖ ≤ M) ∧
      (∀ z ∈ K, ∀ w ∈ K,
        ‖iteratedFDerivWithin ℝ 2 (P ∘ T) K z -
          iteratedFDerivWithin ℝ 2 (P ∘ T) K w‖ ≤
          M * dist z w ^ (α : ℝ)) at hjets

  have hKb : Bornology.IsBounded K :=
    (isBounded_closedBall :
      Bornology.IsBounded (closedBall (0 : E) r)).subset inter_subset_left
  have hlin : IsLinearMap ℝ (fun z : E => z 1) :=
    ⟨by intros; rfl, by intros; rfl⟩
  have hKconv : Convex ℝ K :=
    (convex_closedBall (0 : E) r).inter (convex_halfSpace_ge hlin 0)
  have hKUD : UniqueDiffOn ℝ K :=
    (halfBall_geometry (c := (0 : E)) (by simp) hr).2.2.2

  obtain ⟨B, hBpos, hBbound⟩ :=
    convex_actual_holder_of_hessian hαr hαr1 hKb hKconv hKUD hM
      hjets.1 hjets.2.1 hjets.2.2

  have hreturned := hreturn (P ∘ T) B hBpos.le hBbound
  have hcancel : (P ∘ T) ∘ T.symm = P := by
    funext z
    simp only [Function.comp_apply, T.apply_symm_apply]
  rw [hcancel] at hreturned
  exact ⟨C * B, mul_pos hCpos hBpos, hreturned⟩

end PlanarArxiv.SchauderBridge
