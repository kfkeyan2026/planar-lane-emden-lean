import PaperC2Barrier
import PaperC2SmallSlope

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology
namespace PlanarArxiv.BoundaryBarrier
local notation "E" => EuclideanSpace ℝ (Fin 2)

def graphHeight (χ : ℝ → ℝ) (x : E) : ℝ := x 1-χ (x 0)

theorem graphHeight_contDiff {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) :
    ContDiff ℝ 2 (graphHeight χ) :=
  (EuclideanSpace.proj 1 : E →L[ℝ] ℝ).contDiff.sub
    (hχ.comp (EuclideanSpace.proj 0 : E →L[ℝ] ℝ).contDiff)

theorem graphHeight_fderiv {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (x : E) :
    fderiv ℝ (graphHeight χ) x =
      (EuclideanSpace.proj 1 : E →L[ℝ] ℝ)-deriv χ (x 0) • EuclideanSpace.proj 0 := by
  have hd := (EuclideanSpace.proj 1 : E →L[ℝ] ℝ).hasFDerivAt.sub
    (((hχ.differentiable (by norm_num)) (x 0)).hasFDerivAt.comp x
      (EuclideanSpace.proj 0 : E →L[ℝ] ℝ).hasFDerivAt)
  change HasFDerivAt (graphHeight χ) _ x at hd
  rw [hd.fderiv]
  ext v
  simp only [sub_apply,ContinuousLinearMap.comp_apply,smul_apply,smul_eq_mul]
  rw [fderiv_eq_deriv_mul]

theorem graphHeight_gradient_energy {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (x : E) :
    (fderiv ℝ (graphHeight χ) x).hilbertSchmidtInner (fderiv ℝ (graphHeight χ) x) =
      1+(deriv χ (x 0))^2 := by
  rw [ContinuousLinearMap.hilbertSchmidtInner_eq_sum (EuclideanSpace.basisFun (Fin 2) ℝ),
    graphHeight_fderiv hχ]
  simp [Fin.sum_univ_two]
  ring

theorem graphHeight_lipschitz {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hslope : ∀ t, |deriv χ t| ≤ 1) (x y : E) :
    |graphHeight χ x-graphHeight χ y| ≤ 2*dist x y := by
  have hlip : LipschitzWith 1 χ := by
    apply lipschitzWith_of_nnnorm_deriv_le (hχ.differentiable (by norm_num))
    intro t
    exact_mod_cast hslope t
  have hχxy : |χ (x 0)-χ (y 0)| ≤ |x 0-y 0| := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hlip.dist_le_mul (x 0) (y 0)
  have hcoord (i : Fin 2) : |x i-y i| ≤ dist x y := by
    simpa only [Real.norm_eq_abs,PiLp.sub_apply,dist_eq_norm] using PiLp.norm_apply_le (x-y) i
  have he : graphHeight χ x-graphHeight χ y = (x 1-y 1)-(χ (x 0)-χ (y 0)) := by
    dsimp [graphHeight]; ring
  rw [he]
  exact (abs_sub _ _).trans (by linarith [hcoord 0,hcoord 1])

def graphFoot (χ : ℝ → ℝ) (x : E) : E := WithLp.toLp 2 ![x 0,χ (x 0)]

theorem graphFoot_height (χ : ℝ → ℝ) (x : E) : graphHeight χ (graphFoot χ x)=0 := by
  simp [graphHeight,graphFoot]

theorem graphFoot_distance (χ : ℝ → ℝ) (x : E) :
    dist x (graphFoot χ x)=|graphHeight χ x| := by
  have he : x-graphFoot χ x = EuclideanSpace.single 1 (graphHeight χ x) := by
    ext i
    fin_cases i <;> simp [graphFoot,graphHeight]
  rw [dist_eq_norm,he,PiLp.norm_single,Real.norm_eq_abs]

/-- The original C2 graph already supplies a finite Laplacian bound on a fixed
compact coordinate neighborhood; no bound on third or fourth derivatives occurs. -/
theorem graphHeight_local_laplacian_bound {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ closedBall (0 : E) 1,
      |Laplacian.laplacian (graphHeight χ) x| ≤ B := by
  have hc : Continuous (Laplacian.laplacian (graphHeight χ)) :=
    continuous_iff_continuousAt.mpr (fun _ => (graphHeight_contDiff hχ).contDiffAt.continuousAt_laplacian)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro x hx
  exact (by simpa only [Real.norm_eq_abs] using hB x hx :
    |Laplacian.laplacian (graphHeight χ) x| ≤ B).trans (le_max_left _ _)

end PlanarArxiv.BoundaryBarrier
