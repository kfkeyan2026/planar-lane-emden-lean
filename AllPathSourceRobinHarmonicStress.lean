import AllPathSourceRobinStressAlgebra
import AllPathSourceRobinPartitionIntegration
import SignedGreenClosedKernel
import ReducedCanonicalGreenPole

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace PlanarPDE.AllPathSourceRobin
open RadialPower.ReducedEquations RadialPower.SignedGreen RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem ordinary_covectorStress_contDiffAt {u v : V → ℝ} {n : V → V} {x : V}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hn : ContDiffAt ℝ 1 n x) :
    ContDiffAt ℝ 1 (fun y => covectorStress (fderiv ℝ u y) (fderiv ℝ v y) (n y)) x := by
  have hA := (toDual ℝ V).symm.toContinuousLinearMap.contDiff.contDiffAt.comp x
    (hu.fderiv_right (m := 1) (by norm_num))
  have hB := (toDual ℝ V).symm.toContinuousLinearMap.contDiff.contDiffAt.comp x
    (hv.fderiv_right (m := 1) (by norm_num))
  exact (((hB.inner ℝ hn).smul hA).add ((hA.inner ℝ hn).smul hB)).sub ((hA.inner ℝ hB).smul hn)

theorem ordinary_covectorStress_row_component (u v : V → ℝ) (i j : Fin 2) (x : V) :
    covectorStress (fderiv ℝ u x) (fderiv ℝ v x) (EuclideanSpace.single i 1) j =
      coordinateCrossStress u v i j x := by
  rw [covectorStress_coordinates]
  fin_cases i <;> simp [Fin.sum_univ_two,EuclideanSpace.single,coordinateCrossStress,coordinatePartial]

theorem ordinary_covectorStress_row_divergence {u v : V → ℝ} {x : V}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (i : Fin 2) :
    planarDivergence (fun y => covectorStress (fderiv ℝ u y) (fderiv ℝ v y)
      (EuclideanSpace.single i 1)) x =
      coordinatePartial u i x*Laplacian.laplacian v x+
        coordinatePartial v i x*Laplacian.laplacian u x := by
  let F := fun y => covectorStress (fderiv ℝ u y) (fderiv ℝ v y) (EuclideanSpace.single i 1)
  have hF : DifferentiableAt ℝ F x :=
    (ordinary_covectorStress_contDiffAt hu hv contDiffAt_const).differentiableAt one_ne_zero
  have hd (j : Fin 2) : (fderiv ℝ F x (EuclideanSpace.single j 1)) j =
      coordinatePartial (coordinateCrossStress u v i j) j x := by
    have hh := (EuclideanSpace.proj j : V →L[ℝ] ℝ).hasFDerivAt.comp x hF.hasFDerivAt
    have he : (fun y => F y j)=coordinateCrossStress u v i j := by
      funext y
      exact ordinary_covectorStress_row_component u v i j y
    change HasFDerivAt (fun y => F y j) _ x at hh
    rw [he] at hh
    rw [coordinatePartial,hh.fderiv]
    rfl
  change (fderiv ℝ F x (EuclideanSpace.single 0 1)) 0+
    (fderiv ℝ F x (EuclideanSpace.single 1 1)) 1 = _
  rw [hd,hd]
  simpa only [Fin.sum_univ_two] using coordinateCrossStress_divergence hu hv i

theorem ordinary_covectorStress_radial_divergence_zero {u v : V → ℝ} {x : V}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hu0 : Laplacian.laplacian u x=0) (hv0 : Laplacian.laplacian v x=0) (a : V) :
    planarDivergence (fun y => covectorStress (fderiv ℝ u y) (fderiv ℝ v y) (y-a)) x=0 := by
  let F : Fin 2 → V → V := fun i y =>
    (y i-a i) • covectorStress (fderiv ℝ u y) (fderiv ℝ v y) (EuclideanSpace.single i 1)
  have he : (fun y => covectorStress (fderiv ℝ u y) (fderiv ℝ v y) (y-a)) =
      fun y => ∑ i,F i y := by
    funext y
    ext j
    rw [covectorStress_coordinates]
    simp only [F,Fin.sum_univ_two,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,
      smul_eq_mul,ordinary_covectorStress_row_component]
    simp only [coordinateCrossStress,coordinatePartial,Fin.sum_univ_two]
  have hrow (i : Fin 2) : DifferentiableAt ℝ
      (fun y => covectorStress (fderiv ℝ u y) (fderiv ℝ v y) (EuclideanSpace.single i 1)) x :=
    (ordinary_covectorStress_contDiffAt hu hv contDiffAt_const).differentiableAt one_ne_zero
  have hd (i : Fin 2) : DifferentiableAt ℝ (fun y : V => y i-a i) x :=
    (EuclideanSpace.proj i : V →L[ℝ] ℝ).differentiableAt.sub_const _
  rw [he]
  have hFi (i : Fin 2) : DifferentiableAt ℝ (F i) x := (hd i).smul (hrow i)
  rw [finite_divergence_sum hFi]
  have ht (i : Fin 2) : planarDivergence (F i) x=coordinateCrossStress u v i i x := by
    rw [planar_divergence_smul (hd i) (hrow i),
      ordinary_covectorStress_row_divergence hu hv i,hu0,hv0,mul_zero,mul_zero,
      add_zero,mul_zero,add_zero]
    have hh := (EuclideanSpace.proj i : V →L[ℝ] ℝ).hasFDerivAt (x := x) |>.sub_const (a i)
    change HasFDerivAt (fun y : V => y i-a i) (EuclideanSpace.proj i : V →L[ℝ] ℝ) x at hh
    rw [hh.fderiv]
    exact ordinary_covectorStress_row_component u v i i x
  simp only [ht,Fin.sum_univ_two,coordinateCrossStress,ite_true]
  ring

/-- Actual closed spatial derivative, including the boundary, is continuous
on the original closure with the one genuine pole removed. -/
theorem actual_green_closed_derivative_continuous (D : Domain)
    (hg : ∀ x∈frontier D.region,C4GraphBoundaryAt D.region x) {a : V}
    (ha : a∈D.region) :
    ContinuousOn (fun x => canonicalSpatialDerivative D.isOpen
      (D.compact.isBounded.subset subset_closure) hg (x,a)) (closure D.region \ {a}) := by
  exact (canonicalSpatialDerivative_continuous_closed_off_diagonal D.isOpen
    (D.compact.isBounded.subset subset_closure) hg).comp
    (continuous_id.prodMk continuous_const).continuousOn
    (fun x hx => ⟨hx.1,ha,hx.2⟩)

theorem actual_green_closed_derivative_eq (D : Domain)
    (hg : ∀ x∈frontier D.region,C4GraphBoundaryAt D.region x) (a : V) {x : V}
    (hx : x∈D.region) :
    canonicalSpatialDerivative D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,a) =
      fderiv ℝ (fun y => canonicalGreen D.isOpen
        (D.compact.isBounded.subset subset_closure) hg (y,a)) x := by
  exact fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure)

end PlanarPDE.AllPathSourceRobin
