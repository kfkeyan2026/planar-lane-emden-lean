import ReducedNonlinearStress

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped ContDiff BigOperators

namespace RadialPower.ReversePohozaev

open RadialPower.ReducedEquations
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private def coordinateProjection (i : Fin 2) : Plane →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 => ℝ) i

private theorem coordinateProjection_apply (i : Fin 2) (x : Plane) :
    coordinateProjection i x = x i := by
  rfl

def radialNonlinearStress (p q : ℝ) (u v : Plane → ℝ)
    (ξ : Plane) (j : Fin 2) (x : Plane) : ℝ :=
  ∑ i : Fin 2, (x i - ξ i) * nonlinearStress p q u v i j x

theorem radialNonlinearStress_contDiffAt {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {u v : Plane → ℝ} {ξ x : Plane} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) (j : Fin 2) :
    ContDiffAt ℝ 1 (radialNonlinearStress p q u v ξ j) x := by
  apply ContDiffAt.sum
  intro i _
  have hc : ContDiffAt ℝ 1 (fun y : Plane => y i - ξ i) x := by
    simpa only [coordinateProjection_apply] using
      ((coordinateProjection i).contDiff.contDiffAt.sub contDiffAt_const)
  exact hc.mul (nonlinearStress_contDiffAt hp hq hu hv i j)

theorem radialNonlinearStress_divergence {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {u v : Plane → ℝ} {ξ x : Plane} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x)
    (hpu : -Laplacian.laplacian u x = (max (v x) 0)^p)
    (hpv : -Laplacian.laplacian v x = (max (u x) 0)^q) :
    (∑ j : Fin 2, coordinatePartial (radialNonlinearStress p q u v ξ j) j x) =
      2 * nonlinearEnergy p q u v x := by
  have hc (i : Fin 2) :
      HasFDerivAt (fun y : Plane => y i - ξ i) (coordinateProjection i) x := by
    simpa only [coordinateProjection_apply] using
      ((coordinateProjection i).hasFDerivAt.sub_const (ξ i))
  have hs (i j : Fin 2) :
      DifferentiableAt ℝ (nonlinearStress p q u v i j) x :=
    (nonlinearStress_contDiffAt hp hq hu hv i j).differentiableAt (by norm_num)
  have ht (i j : Fin 2) :
      coordinatePartial
          (fun y : Plane => (y i - ξ i) * nonlinearStress p q u v i j y) j x =
        (if i = j then 1 else 0) * nonlinearStress p q u v i j x +
          (x i - ξ i) * coordinatePartial (nonlinearStress p q u v i j) j x := by
    have hd := (hc i).mul (hs i j).hasFDerivAt
    change HasFDerivAt
      (fun y : Plane => (y i - ξ i) * nonlinearStress p q u v i j y) _ x at hd
    unfold coordinatePartial
    rw [hd.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      coordinateProjection_apply]
    simp [EuclideanSpace.single, add_comm]
  have hj (j : Fin 2) :
      coordinatePartial (radialNonlinearStress p q u v ξ j) j x =
        ∑ i : Fin 2,
          ((if i = j then 1 else 0) * nonlinearStress p q u v i j x +
            (x i - ξ i) * coordinatePartial (nonlinearStress p q u v i j) j x) := by
    have hd0 := (hc 0).differentiableAt.mul (hs 0 j)
    have hd1 := (hc 1).differentiableAt.mul (hs 1 j)
    unfold radialNonlinearStress
    simp only [Fin.sum_univ_two]
    have hadd :
        coordinatePartial
            (fun y : Plane =>
              (y 0 - ξ 0) * nonlinearStress p q u v 0 j y +
                (y 1 - ξ 1) * nonlinearStress p q u v 1 j y) j x =
          coordinatePartial
              (fun y : Plane => (y 0 - ξ 0) * nonlinearStress p q u v 0 j y) j x +
            coordinatePartial
              (fun y : Plane => (y 1 - ξ 1) * nonlinearStress p q u v 1 j y) j x := by
      unfold coordinatePartial
      exact congrArg
        (fun L : Plane →L[ℝ] ℝ => L (EuclideanSpace.single j 1))
        (fderiv_fun_add hd0 hd1)
    rw [hadd, ht, ht]
  have hrow (i : Fin 2) :
      (∑ j : Fin 2, coordinatePartial (nonlinearStress p q u v i j) j x) = 0 := by
    simpa only [add_zero, neg_zero, zero_mul] using
      (nonlinearStress_divergence hp hq hu hv
        (W := 0) (by simpa only [add_zero] using hpu)
        (by simpa only [add_zero] using hpv) i)
  have htrace :
      (∑ i : Fin 2, nonlinearStress p q u v i i x) =
        2 * nonlinearEnergy p q u v x := by
    simp only [Fin.sum_univ_two, nonlinearStress, coordinateCrossStress, ite_true]
    ring
  simp_rw [hj]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hrow, mul_zero, add_zero]
  have hdiag (i : Fin 2) :
      (∑ j : Fin 2,
        (if i = j then (1 : ℝ) else 0) * nonlinearStress p q u v i j x) =
          nonlinearStress p q u v i i x := by
    fin_cases i
    · simp
    · simp
  simp_rw [hdiag]
  exact htrace

end RadialPower.ReversePohozaev
