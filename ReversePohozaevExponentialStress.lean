import ReducedStressDivergence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set
open scoped ContDiff BigOperators

namespace RadialPower.ReversePohozaev

open RadialPower.ReducedEquations

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def exponentialEnergy (u v : Plane → ℝ) (x : Plane) : ℝ :=
  Real.exp (u x) + Real.exp (v x)

def exponentialStress (u v : Plane → ℝ) (i j : Fin 2) (x : Plane) : ℝ :=
  coordinateCrossStress u v i j x +
    if i = j then exponentialEnergy u v x else 0

def radialExponentialStress (u v : Plane → ℝ)
    (ξ : Plane) (j : Fin 2) (x : Plane) : ℝ :=
  ∑ i : Fin 2, (x i - ξ i) * exponentialStress u v i j x

private theorem exponentialCross_contDiffAt {u v : Plane → ℝ} {x : Plane}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (i j : Fin 2) :
    ContDiffAt ℝ 1 (coordinateCrossStress u v i j) x := by
  unfold coordinateCrossStress
  apply ContDiffAt.sub
  · exact ((coordinatePartial_contDiffAt hu i).mul
      (coordinatePartial_contDiffAt hv j)).add
      ((coordinatePartial_contDiffAt hv i).mul
        (coordinatePartial_contDiffAt hu j))
  · by_cases hij : i = j
    · simp only [hij, ite_true]
      apply ContDiffAt.sum
      intro k _
      exact (coordinatePartial_contDiffAt hu k).mul
        (coordinatePartial_contDiffAt hv k)
    · simp only [hij, ite_false]
      exact contDiffAt_const

private theorem exponentialEnergy_contDiffAt {u v : Plane → ℝ} {x : Plane}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    ContDiffAt ℝ 1 (exponentialEnergy u v) x := by
  exact ((hu.of_le (by norm_num)).exp).add
    ((hv.of_le (by norm_num)).exp)

theorem exponentialStress_contDiffAt {u v : Plane → ℝ} {x : Plane}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (i j : Fin 2) :
    ContDiffAt ℝ 1 (exponentialStress u v i j) x := by
  unfold exponentialStress
  apply (exponentialCross_contDiffAt hu hv i j).add
  by_cases hij : i = j
  · simp only [hij, ite_true]
    exact exponentialEnergy_contDiffAt hu hv
  · simp only [hij, ite_false]
    exact contDiffAt_const

theorem exponentialStress_divergence {u v : Plane → ℝ} {x : Plane}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hpu : -Laplacian.laplacian u x = Real.exp (v x))
    (hpv : -Laplacian.laplacian v x = Real.exp (u x))
    (i : Fin 2) :
    (∑ j : Fin 2, coordinatePartial (exponentialStress u v i j) j x) = 0 := by
  have hdu := hu.differentiableAt (by norm_num)
  have hdv := hv.differentiableAt (by norm_num)
  have he (j : Fin 2) :
      coordinatePartial (exponentialEnergy u v) j x =
        Real.exp (u x) * coordinatePartial u j x +
          Real.exp (v x) * coordinatePartial v j x := by
    have hd := hdu.hasFDerivAt.exp.add hdv.hasFDerivAt.exp
    change HasFDerivAt
      (fun y => Real.exp (u y) + Real.exp (v y)) _ x at hd
    unfold coordinatePartial
    change fderiv ℝ (fun y => Real.exp (u y) + Real.exp (v y)) x _ = _
    rw [hd.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  have hdenergy :
      DifferentiableAt ℝ (exponentialEnergy u v) x :=
    (exponentialEnergy_contDiffAt hu hv).differentiableAt (by norm_num)
  have hs (j : Fin 2) :
      coordinatePartial (exponentialStress u v i j) j x =
        coordinatePartial (coordinateCrossStress u v i j) j x +
          if i = j then coordinatePartial (exponentialEnergy u v) j x else 0 := by
    have hdcross :=
      (exponentialCross_contDiffAt hu hv i j).differentiableAt (by norm_num)
    change coordinatePartial
        (fun y => coordinateCrossStress u v i j y +
          if i = j then exponentialEnergy u v y else 0) j x =
      coordinatePartial (coordinateCrossStress u v i j) j x +
        if i = j then coordinatePartial (exponentialEnergy u v) j x else 0
    by_cases hij : i = j
    · subst i
      simp only [ite_true]
      simpa only [coordinatePartial, _root_.add_apply] using
        congrArg
          (fun L : Plane →L[ℝ] ℝ => L (EuclideanSpace.single j 1))
          (fderiv_fun_add hdcross hdenergy)
    · simp only [hij, ite_false, add_zero]
  simp_rw [hs]
  rw [Finset.sum_add_distrib, coordinateCrossStress_divergence hu hv i]
  have hdiag :
      (∑ j : Fin 2,
        if i = j then coordinatePartial (exponentialEnergy u v) j x else 0) =
          coordinatePartial (exponentialEnergy u v) i x := by
    fin_cases i
    · simp
    · simp
  rw [hdiag, he]
  have hlu : Laplacian.laplacian u x = -Real.exp (v x) := by
    linarith [hpu]
  have hlv : Laplacian.laplacian v x = -Real.exp (u x) := by
    linarith [hpv]
  rw [hlu, hlv]
  ring

private def exponentialCoordinateProjection (i : Fin 2) : Plane →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 => ℝ) i

private theorem exponentialCoordinateProjection_apply (i : Fin 2) (x : Plane) :
    exponentialCoordinateProjection i x = x i := by
  rfl

theorem radialExponentialStress_contDiffAt {u v : Plane → ℝ} {ξ x : Plane}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (j : Fin 2) :
    ContDiffAt ℝ 1 (radialExponentialStress u v ξ j) x := by
  apply ContDiffAt.sum
  intro i _
  have hc : ContDiffAt ℝ 1 (fun y : Plane => y i - ξ i) x := by
    simpa only [exponentialCoordinateProjection_apply] using
      ((exponentialCoordinateProjection i).contDiff.contDiffAt.sub contDiffAt_const)
  exact hc.mul (exponentialStress_contDiffAt hu hv i j)

theorem radialExponentialStress_divergence {u v : Plane → ℝ} {ξ x : Plane}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hpu : -Laplacian.laplacian u x = Real.exp (v x))
    (hpv : -Laplacian.laplacian v x = Real.exp (u x)) :
    (∑ j : Fin 2, coordinatePartial (radialExponentialStress u v ξ j) j x) =
      2 * exponentialEnergy u v x := by
  have hc (i : Fin 2) :
      HasFDerivAt (fun y : Plane => y i - ξ i)
        (exponentialCoordinateProjection i) x := by
    simpa only [exponentialCoordinateProjection_apply] using
      ((exponentialCoordinateProjection i).hasFDerivAt.sub_const (ξ i))
  have hs (i j : Fin 2) :
      DifferentiableAt ℝ (exponentialStress u v i j) x :=
    (exponentialStress_contDiffAt hu hv i j).differentiableAt (by norm_num)
  have ht (i j : Fin 2) :
      coordinatePartial
          (fun y : Plane => (y i - ξ i) * exponentialStress u v i j y) j x =
        (if i = j then 1 else 0) * exponentialStress u v i j x +
          (x i - ξ i) * coordinatePartial (exponentialStress u v i j) j x := by
    have hd := (hc i).mul (hs i j).hasFDerivAt
    change HasFDerivAt
      (fun y : Plane => (y i - ξ i) * exponentialStress u v i j y) _ x at hd
    unfold coordinatePartial
    rw [hd.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      exponentialCoordinateProjection_apply]
    simp [EuclideanSpace.single, add_comm]
  have hj (j : Fin 2) :
      coordinatePartial (radialExponentialStress u v ξ j) j x =
        ∑ i : Fin 2,
          ((if i = j then 1 else 0) * exponentialStress u v i j x +
            (x i - ξ i) * coordinatePartial (exponentialStress u v i j) j x) := by
    have hd0 := (hc 0).differentiableAt.mul (hs 0 j)
    have hd1 := (hc 1).differentiableAt.mul (hs 1 j)
    unfold radialExponentialStress
    simp only [Fin.sum_univ_two]
    have hadd :
        coordinatePartial
            (fun y : Plane =>
              (y 0 - ξ 0) * exponentialStress u v 0 j y +
                (y 1 - ξ 1) * exponentialStress u v 1 j y) j x =
          coordinatePartial
              (fun y : Plane => (y 0 - ξ 0) * exponentialStress u v 0 j y) j x +
            coordinatePartial
              (fun y : Plane => (y 1 - ξ 1) * exponentialStress u v 1 j y) j x := by
      unfold coordinatePartial
      exact congrArg
        (fun L : Plane →L[ℝ] ℝ => L (EuclideanSpace.single j 1))
        (fderiv_fun_add hd0 hd1)
    rw [hadd, ht, ht]
  have hrow (i : Fin 2) :
      (∑ j : Fin 2, coordinatePartial (exponentialStress u v i j) j x) = 0 :=
    exponentialStress_divergence hu hv hpu hpv i
  have htrace :
      (∑ i : Fin 2, exponentialStress u v i i x) =
        2 * exponentialEnergy u v x := by
    simp only [Fin.sum_univ_two, exponentialStress, coordinateCrossStress, ite_true]
    ring
  simp_rw [hj]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hrow, mul_zero, add_zero]
  have hdiag (i : Fin 2) :
      (∑ j : Fin 2,
        (if i = j then (1 : ℝ) else 0) * exponentialStress u v i j x) =
          exponentialStress u v i i x := by
    fin_cases i
    · simp
    · simp
  simp_rw [hdiag]
  exact htrace

end RadialPower.ReversePohozaev
