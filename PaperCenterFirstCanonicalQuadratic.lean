import CenterFirstCanonicalQuadratic
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperCenterFirstCanonicalMixedSlice
import CenterFirstEvaluationTaylor

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.MatchingGreen
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectionBoundaryRegularity.ClassicalBridge ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Set E} [CompactSpace (closure Ω)]
attribute [local instance] gradientNormedAddCommGroup gradientNorm gradientNormedSpace

/-- Genuine joint quadratic Taylor control of the actual canonical regular
gradient. Its three ingredients are established from the boundary lifting
and harmonicity; no joint second regularity or Taylor estimate is assumed. -/
theorem regularPart_gradient_joint_quadratic
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {q x : E} (hq : q ∈ Ω) (hx : x ∈ Ω) :
    let K : E × E → E →L[ℝ] ℝ :=
      fun z => fderiv ℝ (fun y => regularPartJoint hΩ hb hg (y,z.1)) z.2
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ z ∈ ball (q,x) r,
      ‖K z-K (q,x)-fderiv ℝ K (q,x) (z-(q,x))‖ ≤ C*‖z-(q,x)‖^2 := by
  intro K
  let A := regularPartGradientMap hΩ hb hg hholder hα₀ hα₀1
  let f : E → E → E →L[ℝ] ℝ := fun a y => K (a,y)
  let D : E → E →L[ℝ] (E →L[ℝ] ℝ) := fun y => fderiv ℝ (fun a => f a y) q
  have he : ∀ a, ∀ y, ∀ hy : y ∈ Ω, f a y = A a ⟨y,subset_closure hy⟩ := by
    intro a y hy
    by_cases ha : a ∈ Ω
    · exact (regularPartGradientMap_eq_spatial_fderiv hΩ hb hg hholder hα₀ hα₀1 ha hy).symm
    · simp only [f, K, regularPartJoint, ha, dite_false, A, regularPartGradientMap,
        ContinuousMap.zero_apply]
      exact (hasFDerivAt_const (0 : ℝ) y).fderiv
  have hA : ContDiffAt ℝ 2 A q :=
    (regularPartGradientMap_contDiffOn_two hΩ hb hg hholder hα₀ hα₀1).contDiffAt (hΩ.mem_nhds hq)
  have hbase : ContDiffAt ℝ 2 (f q) x :=
    (canonical_fixed_pole_gradient_contDiffOn_two hΩ hb hg hq).contDiffAt (hΩ.mem_nhds hx)
  have hD : ContDiffAt ℝ 1 D x :=
    (canonical_fixed_pole_gradient_derivative_contDiffOn hΩ hb hg hholder hα₀ hα₀1 hq).contDiffAt (hΩ.mem_nhds hx)
  have hDe : ∀ y, ∀ hy : y ∈ Ω, ∀ v : E,
      D y v = (fderiv ℝ A q v) ⟨y,subset_closure hy⟩ := by
    intro y hy v
    have hd := (ContinuousMap.evalCLM ℝ (⟨y,subset_closure hy⟩ : closure Ω)).hasFDerivAt.comp q
      (hA.differentiableAt (by norm_num)).hasFDerivAt
    have hfun : (fun a => A a ⟨y,subset_closure hy⟩) = (fun a => f a y) :=
      funext (fun a => (he a y hy).symm)
    change HasFDerivAt (fun a => A a ⟨y,subset_closure hy⟩)
      ((ContinuousMap.evalCLM ℝ (⟨y,subset_closure hy⟩ : closure Ω)).comp (fderiv ℝ A q)) q at hd
    rw [hfun] at hd
    change fderiv ℝ (fun a => f a y) q v = _
    rw [hd.fderiv]
    rfl
  obtain ⟨r, C, hr, hC, hbound⟩ := continuousMap_evaluation_local_quadratic
    hΩ subset_closure A f D hx he hA hbase hD hDe
  have hK : DifferentiableAt ℝ K (q,x) :=
    ((regularPart_spatial_gradient_joint_contDiffOn_one hΩ hb hg hholder hα₀ hα₀1).contDiffAt
      ((hΩ.prod hΩ).mem_nhds ⟨hq,hx⟩)).differentiableAt (by norm_num)
  have hqD : D x = (fderiv ℝ K (q,x)).comp (ContinuousLinearMap.inl ℝ E E) := by
    have hi : HasFDerivAt (fun a : E => (a,x)) (ContinuousLinearMap.inl ℝ E E) q :=
      (hasFDerivAt_id q).prodMk (hasFDerivAt_const x q)
    exact (hK.hasFDerivAt.comp q hi).fderiv
  have hxD : fderiv ℝ (f q) x =
      (fderiv ℝ K (q,x)).comp (ContinuousLinearMap.inr ℝ E E) := by
    exact (hK.hasFDerivAt.comp x ((hasFDerivAt_const q x).prodMk (hasFDerivAt_id x))).fderiv
  have hsum (u v : E) : fderiv ℝ K (q,x) (u,v) = D x u + fderiv ℝ (f q) x v := by
    rw [hqD, hxD]
    change fderiv ℝ K (q,x) (u,v) = fderiv ℝ K (q,x) (u,0) + fderiv ℝ K (q,x) (0,v)
    rw [← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  refine ⟨r, 4*C, hr, by positivity, ?_⟩
  intro z hz
  have hzn : ‖z-(q,x)‖ < r := by simpa only [mem_ball, dist_eq_norm] using hz
  have hqz : z.1 ∈ ball q r := by
    rw [mem_ball, dist_eq_norm]
    exact (norm_fst_le (z-(q,x))).trans_lt hzn
  have hxz : z.2 ∈ ball x r := by
    rw [mem_ball, dist_eq_norm]
    exact (norm_snd_le (z-(q,x))).trans_lt hzn
  have hh := hbound z.1 hqz z.2 hxz
  have hle : (‖z.1-q‖+‖z.2-x‖)^2 ≤ 4*‖z-(q,x)‖^2 := by
    have h1 := norm_fst_le (z-(q,x))
    have h2 := norm_snd_le (z-(q,x))
    have h0 := norm_nonneg (z-(q,x))
    dsimp only [Prod.fst_sub, Prod.snd_sub, Prod.fst, Prod.snd] at h1 h2
    nlinarith [sq_nonneg (‖z.1-q‖-‖z.2-x‖), norm_nonneg (z.1-q), norm_nonneg (z.2-x)]
  calc
    ‖K z-K (q,x)-fderiv ℝ K (q,x) (z-(q,x))‖ =
        ‖f z.1 z.2-f q x-D x (z.1-q)-fderiv ℝ (f q) x (z.2-x)‖ := by
      rw [show z-(q,x) = (z.1-q,z.2-x) from rfl, hsum]
      congr 1
      change K z-K (q,x)-(D x (z.1-q)+fderiv ℝ (f q) x (z.2-x)) =
        K z-K (q,x)-D x (z.1-q)-fderiv ℝ (f q) x (z.2-x)
      abel
    _ ≤ C*(‖z.1-q‖+‖z.2-x‖)^2 := hh
    _ ≤ (4*C)*‖z-(q,x)‖^2 := by nlinarith [mul_le_mul_of_nonneg_left hle hC.le]

end PlanarArxiv.Construction
