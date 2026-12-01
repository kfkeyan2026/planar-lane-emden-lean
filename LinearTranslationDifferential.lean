import ResidualPhysicalPower
import DifferentialGeometry.Analysis.InnerProductSpace.Laplacian

set_option autoImplicit false

noncomputable section

namespace RadialPower.ProjectedLinear

open PowerParameter

local notation "Plane" => RadialLaplacian.Plane

theorem positive_part_power_hasDerivAt {p : ℝ} (hp : 1 < p) (z : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0) ^ p)
      (p * (max z 0) ^ (p - 1)) z := by
  have hp0 : 0 < p := by linarith
  have hpm : 0 < p - 1 := by linarith
  have hfun :
      (fun t : ℝ => positivePowerLog 0 (t, p)) =
        (fun t : ℝ => (max t 0) ^ p) := by
    funext t
    exact RadialPower.Residual.positivePowerLog_zero_eq_max_rpow hp0 t
  have hd :
      positivePowerLogDa 0 (z, p) =
        p * (max z 0) ^ (p - 1) := by
    simp [positivePowerLogDa,
      RadialPower.Residual.positivePowerLog_zero_eq_max_rpow hpm]
  have h := PowerParameter.positivePowerLog_hasDerivAt_a
    (b := 0) (a := z) hp
  rw [hfun, hd] at h
  exact h

theorem scaled_translation_linearized
    {U V : Plane → ℝ} {p : ℝ}
    (hp : 1 < p)
    (hU : ContDiff ℝ 3 U)
    (hV : ContDiff ℝ 1 V)
    (hPDE : ∀ x, -Laplacian.laplacian U x = (max (V x) 0) ^ p)
    (c : ℝ) (e : Plane) :
    ContDiff ℝ 2 (fun x => c * fderiv ℝ U x e) ∧
      ∀ x,
        -Laplacian.laplacian (fun y => c * fderiv ℝ U y e) x =
          p * (max (V x) 0) ^ (p - 1) *
            (c * fderiv ℝ V x e) := by
  have hD : ContDiff ℝ 2 (fun x : Plane => fderiv ℝ U x e) :=
    (hU.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hLap :
      Laplacian.laplacian U =
        (fun x : Plane => -((max (V x) 0) ^ p)) := by
    funext x
    have hx := hPDE x
    linarith
  refine ⟨contDiff_const.mul hD, ?_⟩
  intro x
  have hN :
      HasFDerivAt (fun y : Plane => (max (V y) 0) ^ p)
        ((p * (max (V x) 0) ^ (p - 1)) • fderiv ℝ V x) x :=
    (positive_part_power_hasDerivAt hp (V x)).comp_hasFDerivAt x
      (hV.differentiable (by norm_num) x).hasFDerivAt
  have hLapD :
      fderiv ℝ (Laplacian.laplacian U) x =
        -((p * (max (V x) 0) ^ (p - 1)) • fderiv ℝ V x) := by
    rw [hLap]
    exact hN.neg.fderiv
  have hsmul :
      (c • (fun y : Plane => fderiv ℝ U y e)) =
        (fun y : Plane => c * fderiv ℝ U y e) := by
    funext y
    rfl
  have hScale :
      Laplacian.laplacian (fun y : Plane => c * fderiv ℝ U y e) x =
        c * Laplacian.laplacian (fun y : Plane => fderiv ℝ U y e) x := by
    have hs := InnerProductSpace.laplacian_smul c
      (hD.contDiffAt (x := x))
    rw [hsmul] at hs
    simpa only [smul_eq_mul] using hs
  rw [hScale, hU.contDiffAt.laplacian_fderiv_apply e, hLapD]
  simp only [neg_apply, smul_apply, smul_eq_mul]
  ring

#print axioms positive_part_power_hasDerivAt
#print axioms scaled_translation_linearized

end RadialPower.ProjectedLinear
