import ReversePohozaevIntegral
import ReducedLogPoleGradient

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Metric
open scoped ContDiff

namespace RadialPower.ReversePohozaev

open RadialPower.ReducedEquations RadialPower.ProjectedLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem c1_circle_traces_bounded {R : ℝ} (hR : 0 < R)
    {H : Plane → ℝ} (hH : ContDiffOn ℝ 1 H (ball 0 (2 * R))) :
    ∃ K > 0, ∀ r : ℝ, 0 < r → r ≤ R →
      (Continuous (fun θ => circleNormalDerivative H (physicalCircle 0 r θ) θ) ∧
       Continuous (fun θ => circleTangentDerivative H (physicalCircle 0 r θ) θ)) ∧
      ∀ θ : ℝ, |circleNormalDerivative H (physicalCircle 0 r θ) θ| ≤ K ∧
        |circleTangentDerivative H (physicalCircle 0 r θ) θ| ≤ K := by
  have hsub : closedBall (0 : Plane) R ⊆ ball 0 (2 * R) := by
    intro x hx
    exact mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hx) (by linarith))
  have hD : ContinuousOn (fderiv ℝ H) (ball 0 (2 * R)) :=
    (hH.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn (by norm_num)).congr
      (fun x hx => (fderivWithin_of_isOpen isOpen_ball hx).symm)
  have hnorm :
      ContinuousOn (fun x => ‖fderiv ℝ H x‖)
        (closedBall (0 : Plane) R) :=
    (hD.mono hsub).norm
  have hne : (closedBall (0 : Plane) R).Nonempty :=
    ⟨0, mem_closedBall.mpr (by simpa using hR.le)⟩
  obtain ⟨a, _ha, hmax⟩ :=
    (isCompact_closedBall (0 : Plane) R).exists_isMaxOn hne hnorm
  let M : ℝ := ‖fderiv ℝ H a‖
  have hM : 0 ≤ M := norm_nonneg _
  have hb : ∀ x ∈ closedBall (0 : Plane) R,
      ‖fderiv ℝ H x‖ ≤ M := by
    intro x hx
    exact hmax hx
  have hcoord : ∀ x ∈ closedBall (0 : Plane) R, ∀ i : Fin 2,
      |coordinatePartial H i x| ≤ M := by
    intro x hx i
    have hi := (fderiv ℝ H x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
    have hs : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
      simp
    rw [hs, mul_one] at hi
    have hi' : |coordinatePartial H i x| ≤ ‖fderiv ℝ H x‖ := by
      simpa [coordinatePartial] using hi
    exact hi'.trans (hb x hx)
  have hpartial : ∀ i : Fin 2,
      ContinuousOn (coordinatePartial H i) (ball 0 (2 * R)) := by
    intro i
    exact hD.clm_apply continuousOn_const
  have hn : Continuous (fun θ : ℝ => circleNormal θ) := by
    have hc : Continuous (fun θ : ℝ =>
        WithLp.toLp 2 (fun i : Fin 2 =>
          (![Real.cos θ, Real.sin θ] : Fin 2 → ℝ) i)) := by
      simpa only [Function.comp_def] using
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
          (continuous_pi (fun i => by
            fin_cases i
            · exact Real.continuous_cos
            · exact Real.continuous_sin))
    exact hc
  refine ⟨2 * (M + 1), by positivity, ?_⟩
  intro r hr hrR
  have hx : ∀ θ : ℝ, physicalCircle 0 r θ ∈ closedBall (0 : Plane) R := by
    intro θ
    rw [physicalCircle_eq_circle]
    apply mem_closedBall.mpr
    rw [dist_eq_norm]
    exact (circlePoint_dist (0 : Plane) hr.le θ).le.trans hrR
  have hcircle : Continuous (fun θ : ℝ => physicalCircle 0 r θ) := by
    simp_rw [physicalCircle_eq_circle]
    exact continuous_const.add (hn.const_smul r)
  have hp : ∀ i : Fin 2,
      Continuous (fun θ : ℝ => coordinatePartial H i (physicalCircle 0 r θ)) := by
    intro i
    apply continuous_iff_continuousAt.mpr
    intro θ
    simpa only [Function.comp_def] using
      ((hpartial i).continuousAt
        (isOpen_ball.mem_nhds (hsub (hx θ)))).comp hcircle.continuousAt
  constructor
  · constructor
    · exact ((hp 0).mul Real.continuous_cos).add
        ((hp 1).mul Real.continuous_sin)
    · exact ((hp 0).neg.mul Real.continuous_sin).add
        ((hp 1).mul Real.continuous_cos)
  · intro θ
    have h0 := hcoord (physicalCircle 0 r θ) (hx θ) 0
    have h1 := hcoord (physicalCircle 0 r θ) (hx θ) 1
    have hc : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have hs : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have h0c :
        |coordinatePartial H 0 (physicalCircle 0 r θ) * Real.cos θ| ≤ M := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans
        (by simpa using h0)
    have h0s :
        |-coordinatePartial H 0 (physicalCircle 0 r θ) * Real.sin θ| ≤ M := by
      rw [abs_mul, abs_neg]
      exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans
        (by simpa using h0)
    have h1s :
        |coordinatePartial H 1 (physicalCircle 0 r θ) * Real.sin θ| ≤ M := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans
        (by simpa using h1)
    have h1c :
        |coordinatePartial H 1 (physicalCircle 0 r θ) * Real.cos θ| ≤ M := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans
        (by simpa using h1)
    constructor
    · unfold circleNormalDerivative
      exact (abs_add_le _ _).trans
        ((add_le_add h0c h1s).trans (by linarith))
    · unfold circleTangentDerivative
      exact (abs_add_le _ _).trans
        ((add_le_add h0s h1c).trans (by linarith))

end RadialPower.ReversePohozaev
