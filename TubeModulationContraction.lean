import UniqueReducedZeroConvex
import Mathlib.Topology.MetricSpace.Contracting

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set Filter Metric
open scoped Topology

namespace RadialPower.TubeModulation

theorem exists_unique_zero_of_small_normalized_derivative
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (F : X → X) (L : X ≃L[ℝ] X) {r : ℝ} (hr : 0 ≤ r)
    (hF : ∀ x ∈ closedBall (0 : X) r, DifferentiableAt ℝ F x)
    (hbase : ‖L.symm (F 0)‖ ≤ r / 2)
    (hD : ∀ x ∈ closedBall (0 : X) r,
      ‖ContinuousLinearMap.id ℝ X -
        L.symm.toContinuousLinearMap.comp (fderiv ℝ F x)‖ ≤ (1 / 2 : ℝ)) :
    ∃ x : X, ‖x‖ ≤ r ∧ F x = 0 ∧ ‖x‖ ≤ 2 * ‖L.symm (F 0)‖ ∧
      ∀ y : X, ‖y‖ ≤ r → F y = 0 → y = x := by
  let T : X → X := fun x => x - L.symm (F x)
  have hder (x : X) (hx : x ∈ closedBall (0 : X) r) :
      HasFDerivAt T
        (ContinuousLinearMap.id ℝ X -
          L.symm.toContinuousLinearMap.comp (fderiv ℝ F x)) x := by
    exact (hasFDerivAt_id (𝕜 := ℝ) x).sub
      (L.symm.toContinuousLinearMap.hasFDerivAt.comp x (hF x hx).hasFDerivAt)
  have hlip : LipschitzOnWith (1 / 2) T (closedBall (0 : X) r) := by
    apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x hx => (hder x hx).differentiableAt)
    · intro x hx
      rw [(hder x hx).fderiv]
      exact_mod_cast hD x hx
    · exact convex_closedBall _ _
  have hzero : (0 : X) ∈ closedBall (0 : X) r :=
    mem_closedBall_self hr
  have hTzero : ‖T 0‖ = ‖L.symm (F 0)‖ := by
    change ‖(0 : X) - L.symm (F 0)‖ = _
    rw [zero_sub, norm_neg]
  have hsize (x : X) (hx : x ∈ closedBall (0 : X) r) :
      ‖T x‖ ≤ (1 / 2 : ℝ) * ‖x‖ + ‖L.symm (F 0)‖ := by
    have hd := hlip.dist_le_mul x hx 0 hzero
    simp only [dist_eq_norm, sub_zero] at hd
    norm_num at hd
    calc
      ‖T x‖ = ‖(T x - T 0) + T 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖T x - T 0‖ + ‖T 0‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖x‖ + ‖L.symm (F 0)‖ := by
        rw [hTzero]
        exact add_le_add hd le_rfl
  have hmap : MapsTo T (closedBall (0 : X) r) (closedBall (0 : X) r) := by
    intro x hx
    have hxr : ‖x‖ ≤ r := by
      simpa only [mem_closedBall, dist_zero_right] using hx
    rw [mem_closedBall, dist_zero_right]
    exact (hsize x hx).trans (by linarith)
  have hcontract : ContractingWith (1 / 2) (hmap.restrict T _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    exact hlip.dist_le_mul x x.property y y.property
  obtain ⟨x, hx, hfix, _, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hmap hcontract hzero
    (edist_ne_top (0 : X) (T 0))
  have hxr : ‖x‖ ≤ r := by
    simpa only [mem_closedBall, dist_zero_right] using hx
  have hres : L.symm (F x) = 0 := by
    have he : L.symm (F x) = x - T x := by
      dsimp [T]
      abel
    rw [hfix, sub_self] at he
    exact he
  have hFx : F x = 0 := by
    apply L.symm.injective
    simpa only [map_zero] using hres
  have hquant : ‖x‖ ≤ 2 * ‖L.symm (F 0)‖ := by
    have hs := hsize x hx
    rw [hfix] at hs
    linarith
  refine ⟨x, hxr, hFx, hquant, ?_⟩
  intro y hyr hFy
  have hy : y ∈ closedBall (0 : X) r := by
    simpa only [mem_closedBall, dist_zero_right] using hyr
  have hTy : T y = y := by
    change y - L.symm (F y) = y
    rw [hFy, map_zero, sub_zero]
  have hd := hlip.dist_le_mul y hy x hx
  rw [hTy, hfix] at hd
  norm_num at hd
  have he : dist y x = 0 := by
    nlinarith [dist_nonneg (x := y) (y := x)]
  exact dist_eq_zero.mp he

end RadialPower.TubeModulation
