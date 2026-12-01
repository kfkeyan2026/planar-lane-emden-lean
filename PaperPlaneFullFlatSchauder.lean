import PaperPlaneFlatSchauder
import PaperPlaneJetBounds

/-!
# Planar flat-boundary Schauder estimate

A compact classical a priori estimate on the closed upper half-plane
with zero Dirichlet trace and general Laplacian trace.
-/

noncomputable section

open Laplacian
open scoped NNReal

namespace PlanarArxiv.OAIBoundary

open DifferentialGeometry.Analysis.Schauder

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem fullFlat_continuous_laplacian {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) : Continuous (laplacian u) := by
  exact continuous_iff_continuousAt.mpr (fun _ => hu.contDiffAt.continuousAt_laplacian)

private theorem fullFlat_hessian_norm_sub (u : E → ℝ) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ =
      ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ := by
  rw [← (hessianCurryEquiv E ℝ).norm_map
    (iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y),
    map_sub, hessianCurryEquiv_iteratedFDeriv_two_eq_fderiv,
    hessianCurryEquiv_iteratedFDeriv_two_eq_fderiv]

/-- The compact planar flat-boundary estimate with zero Dirichlet trace.
The constant depends only on the Hölder exponent and the forcing support radius. -/
theorem halfspace_schauder_full_forcing
    {α : ℝ≥0} (hα : 0 < α) (hαone : α < 1)
    {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : E → ℝ) (M H : ℝ),
        ContDiff ℝ 2 u →
        HasCompactSupport u →
        (∀ x, x 1 = 0 → u x = 0) →
        (∀ x, R < ‖x‖ → laplacian u x = 0) →
        0 ≤ M →
        0 ≤ H →
        (∀ x, 0 ≤ x 1 → |u x| ≤ M) →
        (∀ x, 0 ≤ x 1 → |laplacian u x| ≤ M) →
        (∀ x, 0 ≤ x 1 → ∀ y, 0 ≤ y 1 →
          |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ (α : ℝ)) →
        ∀ x, 0 ≤ x 1 → ∀ y, 0 ≤ y 1 →
          ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
            C * (M + H) * ‖x - y‖ ^ (α : ℝ) := by
  obtain ⟨Cflat, _, hflat⟩ := halfspace_schauder_zero_trace_forcing hα hαone
  have hαR : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hαoneR : (α : ℝ) < 1 := by exact_mod_cast hαone
  obtain ⟨CJ, hCJ, hlift⟩ :=
    planar_boundary_laplacian_lift_bounds hαR hαoneR hR
  let C : ℝ := 1 + 2 * (Cflat : ℝ) * (1 + 4 * CJ) + CJ
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro u M H hu huc huz hs hM hH huM hlapM hholder
  obtain ⟨W, hw, hwc, _, hwz, _, hwtrace, hwM, _, _, hwholder, hwlM, hwlholder⟩ :=
    hlift (laplacian u) (fullFlat_continuous_laplacian hu) H hH hs hholder
  let U : E → ℝ := u - W
  have hU : ContDiff ℝ 2 U := hu.sub hw
  have hUc : HasCompactSupport U := huc.sub hwc
  have hUz (x : E) (hx : x 1 = 0) : U x = 0 := by
    change u x - W x = 0
    rw [huz x hx, hwz x hx, sub_zero]
  have hUlap (x : E) : laplacian U x = laplacian u x - laplacian W x := by
    exact (hu.contDiffAt (x := x)).laplacian_sub (hw.contDiffAt (x := x))
  have hUtrace (x : E) (hx : x 1 = 0) : laplacian U x = 0 := by
    rw [hUlap x, hwtrace x hx, sub_self]
  let M' : ℝ≥0 := ⟨M + 2 * CJ * H, by positivity⟩
  let H' : ℝ≥0 := ⟨(1 + 2 * CJ) * H, by positivity⟩
  have hUM (x : E) (hx : 0 ≤ x 1) : |U x| ≤ (M' : ℝ) := by
    change |u x - W x| ≤ M + 2 * CJ * H
    have hW : |W x| ≤ 2 * CJ * H :=
      (hwM x).trans (by nlinarith [mul_nonneg hCJ.le hH])
    exact (abs_sub _ _).trans (add_le_add (huM x hx) hW)
  have hUlapM (x : E) (hx : 0 ≤ x 1) : |laplacian U x| ≤ (M' : ℝ) := by
    change |laplacian U x| ≤ M + 2 * CJ * H
    rw [hUlap x]
    exact (abs_sub _ _).trans (add_le_add (hlapM x hx) (hwlM x))
  have hUholder (x : E) (hx : 0 ≤ x 1) (y : E) (hy : 0 ≤ y 1) :
      |laplacian U x - laplacian U y| ≤ (H' : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
    rw [hUlap x, hUlap y]
    calc
      |(laplacian u x - laplacian W x) - (laplacian u y - laplacian W y)| =
          |(laplacian u x - laplacian u y) - (laplacian W x - laplacian W y)| := by
        congr 1
        ring
      _ ≤ |laplacian u x - laplacian u y| + |laplacian W x - laplacian W y| :=
        abs_sub _ _
      _ ≤ H * ‖x - y‖ ^ (α : ℝ) + (2 * CJ * H) * ‖x - y‖ ^ (α : ℝ) :=
        add_le_add (hholder x hx y hy) (hwlholder x y)
      _ = (H' : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
        change _ = ((1 + 2 * CJ) * H) * ‖x - y‖ ^ (α : ℝ)
        ring
  have hu₁ : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hw₁ : Differentiable ℝ W := hw.differentiable (by norm_num)
  have hu₂ : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hw₂ : Differentiable ℝ (fderiv ℝ W) :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  let D₂ (v : E → ℝ) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
    fderiv ℝ (fderiv ℝ v) z
  have hfirst : fderiv ℝ U = fderiv ℝ u - fderiv ℝ W := by
    funext z
    exact fderiv_sub (hu₁ z) (hw₁ z)
  have hsecond (z : E) : D₂ u z = D₂ U z + D₂ W z := by
    have hz : D₂ U z = D₂ u z - D₂ W z := by
      change fderiv ℝ (fderiv ℝ U) z = _
      rw [hfirst]
      exact fderiv_sub (hu₂ z) (hw₂ z)
    rw [hz, sub_add_cancel]
  intro x hx y hy
  have hflatxy := hflat U M' H' hU hUc hUz hUtrace hUM hUlapM hUholder x hx y hy
  have hUxy :
      ‖D₂ U x - D₂ U y‖ ≤
        ((Cflat : ℝ) * (M + (1 + 4 * CJ) * H)) * ‖x - y‖ ^ (α : ℝ) := by
    change ‖fderiv ℝ (fderiv ℝ U) x - fderiv ℝ (fderiv ℝ U) y‖ ≤ _
    rw [fullFlat_hessian_norm_sub]
    push_cast at hflatxy
    change ‖iteratedFDeriv ℝ 2 U x - iteratedFDeriv ℝ 2 U y‖ ≤
      ((Cflat : ℝ) * ((M + 2 * CJ * H) + (1 + 2 * CJ) * H)) *
        ‖x - y‖ ^ (α : ℝ) at hflatxy
    have hsum : (M + 2 * CJ * H) + (1 + 2 * CJ) * H =
        M + (1 + 4 * CJ) * H := by ring
    rw [hsum] at hflatxy
    exact hflatxy
  have hsum : M + (1 + 4 * CJ) * H ≤ (1 + 4 * CJ) * (M + H) := by
    nlinarith [mul_nonneg hCJ.le hM]
  have hcoef :
      (Cflat : ℝ) * (M + (1 + 4 * CJ) * H) + CJ * H ≤ C * (M + H) := by
    calc
      _ ≤ (Cflat : ℝ) * ((1 + 4 * CJ) * (M + H)) + CJ * (M + H) :=
        add_le_add (mul_le_mul_of_nonneg_left hsum Cflat.coe_nonneg)
          (mul_le_mul_of_nonneg_left (by linarith) hCJ.le)
      _ = ((Cflat : ℝ) * (1 + 4 * CJ) + CJ) * (M + H) := by ring
      _ ≤ C * (M + H) := by
        apply mul_le_mul_of_nonneg_right _ (add_nonneg hM hH)
        have hprod : 0 ≤ (Cflat : ℝ) * (1 + 4 * CJ) := by positivity
        dsimp [C]
        linarith
  change ‖D₂ u x - D₂ u y‖ ≤ _
  rw [hsecond x, hsecond y]
  calc
    ‖(D₂ U x + D₂ W x) - (D₂ U y + D₂ W y)‖ =
        ‖(D₂ U x - D₂ U y) + (D₂ W x - D₂ W y)‖ := by
      congr 1
      abel
    _ ≤ ‖D₂ U x - D₂ U y‖ + ‖D₂ W x - D₂ W y‖ := norm_add_le _ _
    _ ≤ ((Cflat : ℝ) * (M + (1 + 4 * CJ) * H)) * ‖x - y‖ ^ (α : ℝ) +
        (CJ * H) * ‖x - y‖ ^ (α : ℝ) :=
      add_le_add hUxy (hwholder x y)
    _ = ((Cflat : ℝ) * (M + (1 + 4 * CJ) * H) + CJ * H) *
        ‖x - y‖ ^ (α : ℝ) := by ring
    _ ≤ C * (M + H) * ‖x - y‖ ^ (α : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (norm_nonneg _) _)

end PlanarArxiv.OAIBoundary
