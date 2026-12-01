import LinearDiskDivergence

set_option autoImplicit false

noncomputable section

open Set MeasureTheory InnerProductSpace DifferentialGeometry.Analysis
open scoped Topology ContDiff

namespace RadialPower.ProjectedLinear

private theorem continuous_laplacian {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (Laplacian.laplacian f) := by
  exact continuous_iff_continuousAt.mpr
    (fun z => (hf.contDiffAt (x := z)).continuousAt_laplacian)

theorem integral_green_closedBall {u v : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) {R : ℝ} (hR : 0 < R) :
    (∫ z in Metric.closedBall (0 : ℂ) R,
      u z * Laplacian.laplacian v z - v z * Laplacian.laplacian u z) =
      ∫ θ in -Real.pi..Real.pi, greenRadialFlux u v R θ := by
  have hreg (e : ℂ) :
      ContDiff ℝ 1
        (fun z => u z * fderiv ℝ v z e - v z * fderiv ℝ u z e) := by
    exact ((hu.of_le (by norm_num)).mul
      ((hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)).sub
      ((hv.of_le (by norm_num)).mul
        ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const))
  have h := integral_complexDivergence_closedBall (hreg 1) (hreg Complex.I) hR
  simp only [complexDivergence_green hu.contDiffAt hv.contDiffAt] at h
  rw [h]
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [greenRadialFlux, apply_polar_unit]
  ring

theorem coupled_weighted_mass_identity {u v Su Sv f g A B A0 B0 h1 h2 : ℂ → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hSu : ContDiff ℝ 2 Su) (hSv : ContDiff ℝ 2 Sv)
    {R su sv : ℝ} (hR : 0 < R)
    (hpu : ∀ z ∈ Metric.closedBall (0 : ℂ) R, -Laplacian.laplacian u z = f z)
    (hpv : ∀ z ∈ Metric.closedBall (0 : ℂ) R, -Laplacian.laplacian v z = g z)
    (hpSu : ∀ z ∈ Metric.closedBall (0 : ℂ) R, -Laplacian.laplacian Su z = A0 z * Sv z)
    (hpSv : ∀ z ∈ Metric.closedBall (0 : ℂ) R, -Laplacian.laplacian Sv z = B0 z * Su z)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) R, f z = A z * v z + h1 z)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) R, g z = B z * u z + h2 z)
    (hbSu : ∀ θ : ℝ, Su (Complex.polarCoord.symm (R,θ)) = su)
    (hbSv : ∀ θ : ℝ, Sv (Complex.polarCoord.symm (R,θ)) = sv) :
    sv * (∫ z in Metric.closedBall (0 : ℂ) R, f z) +
      su * (∫ z in Metric.closedBall (0 : ℂ) R, g z) +
      (∫ θ in -Real.pi..Real.pi, R *
        (u (Complex.polarCoord.symm (R,θ)) * fderiv ℝ Sv (Complex.polarCoord.symm (R,θ)) (Complex.polarCoord.symm (1,θ)) +
         v (Complex.polarCoord.symm (R,θ)) * fderiv ℝ Su (Complex.polarCoord.symm (R,θ)) (Complex.polarCoord.symm (1,θ)))) =
    ∫ z in Metric.closedBall (0 : ℂ) R,
      Sv z * h1 z + Su z * h2 z + (A z - A0 z) * Sv z * v z + (B z - B0 z) * Su z * u z := by
  let Z : ℝ → ℂ := fun θ => Complex.polarCoord.symm (R, θ)
  let E : ℝ → ℂ := fun θ => Complex.polarCoord.symm (1, θ)
  let Nu : ℝ → ℝ := fun θ => R * fderiv ℝ u (Z θ) (E θ)
  let Nv : ℝ → ℝ := fun θ => R * fderiv ℝ v (Z θ) (E θ)
  let W : ℝ → ℝ := fun θ =>
    R * (u (Z θ) * fderiv ℝ Sv (Z θ) (E θ) +
      v (Z θ) * fderiv ℝ Su (Z θ) (E θ))
  have hZ : Continuous Z := by
    simp only [Z, Complex.polarCoord_symm_apply]
    fun_prop
  have hE : Continuous E := by
    simp only [E, Complex.polarCoord_symm_apply]
    fun_prop
  have hnormal (w : ℂ → ℝ) (hw : ContDiff ℝ 2 w) :
      Continuous (fun θ => fderiv ℝ w (Z θ) (E θ)) :=
    ((hw.continuous_fderiv (by norm_num)).comp hZ).clm_apply hE
  have hNu : Continuous Nu := continuous_const.mul (hnormal u hu)
  have hNv : Continuous Nv := continuous_const.mul (hnormal v hv)
  have hW : Continuous W :=
    continuous_const.mul
      (((hu.continuous.comp hZ).mul (hnormal Sv hSv)).add
        ((hv.continuous.comp hZ).mul (hnormal Su hSu)))
  have hNui : IntervalIntegrable Nu volume (-Real.pi) Real.pi :=
    hNu.intervalIntegrable (-Real.pi) Real.pi
  have hNvi : IntervalIntegrable Nv volume (-Real.pi) Real.pi :=
    hNv.intervalIntegrable (-Real.pi) Real.pi
  have hWi : IntervalIntegrable W volume (-Real.pi) Real.pi :=
    hW.intervalIntegrable (-Real.pi) Real.pi
  have hmu :
      (∫ θ in -Real.pi..Real.pi, Nu θ) =
        -(∫ z in Metric.closedBall (0 : ℂ) R, f z) := by
    calc
      (∫ θ in -Real.pi..Real.pi, Nu θ) =
          ∫ z in Metric.closedBall (0 : ℂ) R, Laplacian.laplacian u z :=
        (integral_laplacian_closedBall hu hR).symm
      _ = ∫ z in Metric.closedBall (0 : ℂ) R, -f z := by
        apply setIntegral_congr_fun measurableSet_closedBall
        intro z hz
        dsimp only
        linarith [hpu z hz]
      _ = -(∫ z in Metric.closedBall (0 : ℂ) R, f z) := by
        rw [integral_neg]
  have hmv :
      (∫ θ in -Real.pi..Real.pi, Nv θ) =
        -(∫ z in Metric.closedBall (0 : ℂ) R, g z) := by
    calc
      (∫ θ in -Real.pi..Real.pi, Nv θ) =
          ∫ z in Metric.closedBall (0 : ℂ) R, Laplacian.laplacian v z :=
        (integral_laplacian_closedBall hv hR).symm
      _ = ∫ z in Metric.closedBall (0 : ℂ) R, -g z := by
        apply setIntegral_congr_fun measurableSet_closedBall
        intro z hz
        dsimp only
        linarith [hpv z hz]
      _ = -(∫ z in Metric.closedBall (0 : ℂ) R, g z) := by
        rw [integral_neg]
  have hboundary :
      (∫ θ in -Real.pi..Real.pi,
        greenRadialFlux u Sv R θ + greenRadialFlux v Su R θ) =
      (∫ θ in -Real.pi..Real.pi, W θ) -
        (sv * (∫ θ in -Real.pi..Real.pi, Nu θ) +
          su * (∫ θ in -Real.pi..Real.pi, Nv θ)) := by
    calc
      (∫ θ in -Real.pi..Real.pi,
          greenRadialFlux u Sv R θ + greenRadialFlux v Su R θ) =
          ∫ θ in -Real.pi..Real.pi, W θ - (sv * Nu θ + su * Nv θ) := by
        apply intervalIntegral.integral_congr
        intro θ _
        simp only [greenRadialFlux, W, Nu, Nv, Z, E, hbSu, hbSv]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub hWi
          ((hNui.const_mul sv).add (hNvi.const_mul su)),
          intervalIntegral.integral_add (hNui.const_mul sv) (hNvi.const_mul su)]
        simp only [intervalIntegral.integral_const_mul]
  have hflux_u :
      IntervalIntegrable (greenRadialFlux u Sv R) volume (-Real.pi) Real.pi := by
    have hc : Continuous (greenRadialFlux u Sv R) := by
      change Continuous (fun θ =>
        R * (u (Z θ) * fderiv ℝ Sv (Z θ) (E θ) -
          Sv (Z θ) * fderiv ℝ u (Z θ) (E θ)))
      exact continuous_const.mul
        (((hu.continuous.comp hZ).mul (hnormal Sv hSv)).sub
          ((hSv.continuous.comp hZ).mul (hnormal u hu)))
    exact hc.intervalIntegrable _ _
  have hflux_v :
      IntervalIntegrable (greenRadialFlux v Su R) volume (-Real.pi) Real.pi := by
    have hc : Continuous (greenRadialFlux v Su R) := by
      change Continuous (fun θ =>
        R * (v (Z θ) * fderiv ℝ Su (Z θ) (E θ) -
          Su (Z θ) * fderiv ℝ v (Z θ) (E θ)))
      exact continuous_const.mul
        (((hv.continuous.comp hZ).mul (hnormal Su hSu)).sub
          ((hSu.continuous.comp hZ).mul (hnormal v hv)))
    exact hc.intervalIntegrable _ _
  have hiu :
      IntegrableOn
        (fun z => u z * Laplacian.laplacian Sv z -
          Sv z * Laplacian.laplacian u z)
        (Metric.closedBall (0 : ℂ) R) :=
    ((hu.continuous.mul (continuous_laplacian hSv)).sub
      (hSv.continuous.mul (continuous_laplacian hu))).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)
  have hiv :
      IntegrableOn
        (fun z => v z * Laplacian.laplacian Su z -
          Su z * Laplacian.laplacian v z)
        (Metric.closedBall (0 : ℂ) R) :=
    ((hv.continuous.mul (continuous_laplacian hSu)).sub
      (hSu.continuous.mul (continuous_laplacian hv))).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)
  have hmass :
      (∫ z in Metric.closedBall (0 : ℂ) R,
        Sv z * h1 z + Su z * h2 z +
          (A z - A0 z) * Sv z * v z + (B z - B0 z) * Su z * u z) =
      ∫ θ in -Real.pi..Real.pi,
        greenRadialFlux u Sv R θ + greenRadialFlux v Su R θ := by
    calc
      _ = ∫ z in Metric.closedBall (0 : ℂ) R,
          (u z * Laplacian.laplacian Sv z - Sv z * Laplacian.laplacian u z) +
          (v z * Laplacian.laplacian Su z - Su z * Laplacian.laplacian v z) := by
        apply setIntegral_congr_fun measurableSet_closedBall
        intro z hz
        dsimp only
        have hlu : Laplacian.laplacian u z = -(A z * v z + h1 z) := by
          linarith [hpu z hz, hf z hz]
        have hlv : Laplacian.laplacian v z = -(B z * u z + h2 z) := by
          linarith [hpv z hz, hg z hz]
        have hlSu : Laplacian.laplacian Su z = -(A0 z * Sv z) := by
          linarith [hpSu z hz]
        have hlSv : Laplacian.laplacian Sv z = -(B0 z * Su z) := by
          linarith [hpSv z hz]
        rw [hlu, hlv, hlSu, hlSv]
        ring
      _ = _ := by
        rw [integral_add hiu hiv,
          integral_green_closedBall hu hSv hR,
          integral_green_closedBall hv hSu hR,
          intervalIntegral.integral_add hflux_u hflux_v]
  rw [hmu, hmv] at hboundary
  change sv * (∫ z in Metric.closedBall (0 : ℂ) R, f z) +
    su * (∫ z in Metric.closedBall (0 : ℂ) R, g z) +
    (∫ θ in -Real.pi..Real.pi, W θ) = _
  rw [hmass, hboundary]
  ring

end RadialPower.ProjectedLinear
