import AllPathSourceRobinClosedStress
import PaperC2UniqueDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.AllPathSourceRobin
open RadialPower.ReducedEquations
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.BoundaryFlux
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The real Cauchy--Riemann equations for a genuine planar differential. -/
def ConformalDifferential (L : Plane →L[ℝ] Plane) : Prop :=
  L (EuclideanSpace.single 0 1) 0=L (EuclideanSpace.single 1 1) 1 ∧
  L (EuclideanSpace.single 1 1) 0= -L (EuclideanSpace.single 0 1) 1

theorem coordinatePartial_field {X : Plane→Plane} {x : Plane}
    (hX : DifferentiableAt ℝ X x) (i j : Fin 2) :
    coordinatePartial (fun y=>X y i) j x=(fderiv ℝ X x (EuclideanSpace.single j 1)) i := by
  have hd := (PiLp.proj 2 (fun _ : Fin 2=>ℝ) i).hasFDerivAt.comp x hX.hasFDerivAt
  change HasFDerivAt (fun y=>X y i) _ x at hd
  rw [coordinatePartial,hd.fderiv]
  rfl

def vectorNonlinearStress (p q : ℝ) (u v : Plane→ℝ)
    (X : Plane→Plane) (j : Fin 2) (x : Plane) : ℝ :=
  ∑ i : Fin 2, X x i*nonlinearStress p q u v i j x

theorem vectorNonlinearStress_contDiffAt {p q : ℝ} (hp : 0<p) (hq : 0<q)
    {u v : Plane→ℝ} {X : Plane→Plane} {x : Plane}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hX : ContDiffAt ℝ 1 X x) (j : Fin 2) :
    ContDiffAt ℝ 1 (vectorNonlinearStress p q u v X j) x := by
  apply ContDiffAt.sum
  intro i _
  have hc : ContDiffAt ℝ 1 (fun y=>X y i) x :=
    (PiLp.proj 2 (fun _ : Fin 2=>ℝ) i : Plane→L[ℝ] ℝ).contDiff.contDiffAt.comp x hX
  exact hc.mul (nonlinearStress_contDiffAt hp hq hu hv i j)

/-- Contraction of the real trace-free stress with a holomorphic differential
vanishes; only the nonlinear potential contributes to the divergence. -/
theorem conformal_stress_contraction {p q : ℝ} {u v : Plane→ℝ}
    {X : Plane→Plane} {x : Plane} (hX : DifferentiableAt ℝ X x)
    (hCR : ConformalDifferential (fderiv ℝ X x)) :
    (∑ i : Fin 2,∑ j : Fin 2,
      coordinatePartial (fun y=>X y i) j x*nonlinearStress p q u v i j x)=
      nonlinearEnergy p q u v x*planarDivergence X x := by
  simp_rw [coordinatePartial_field hX]
  simp only [Fin.sum_univ_two,nonlinearStress,coordinateCrossStress,
    show (0:Fin 2)≠1 by decide,show (1:Fin 2)≠0 by decide,ite_true,ite_false,add_zero,sub_zero]
  unfold planarDivergence
  rw [hCR.1,hCR.2]
  ring

theorem vectorNonlinearStress_divergence {p q : ℝ} (hp : 0<p) (hq : 0<q)
    {u v : Plane→ℝ} {X : Plane→Plane} {x : Plane}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hX : ContDiffAt ℝ 1 X x) (hCR : ConformalDifferential (fderiv ℝ X x))
    (hpu : -Laplacian.laplacian u x=(max (v x) 0)^p)
    (hpv : -Laplacian.laplacian v x=(max (u x) 0)^q) :
    (∑ j : Fin 2,coordinatePartial (vectorNonlinearStress p q u v X j) j x)=
      nonlinearEnergy p q u v x*planarDivergence X x := by
  have hc (i : Fin 2) : DifferentiableAt ℝ (fun y=>X y i) x :=
    (PiLp.proj 2 (fun _ : Fin 2=>ℝ) i : Plane→L[ℝ] ℝ).differentiableAt.comp x
      (hX.differentiableAt one_ne_zero)
  have hs (i j : Fin 2) : DifferentiableAt ℝ (nonlinearStress p q u v i j) x :=
    (nonlinearStress_contDiffAt hp hq hu hv i j).differentiableAt one_ne_zero
  have ht (i j : Fin 2) :
      coordinatePartial (fun y=>X y i*nonlinearStress p q u v i j y) j x=
        coordinatePartial (fun y=>X y i) j x*nonlinearStress p q u v i j x+
          X x i*coordinatePartial (nonlinearStress p q u v i j) j x := by
    have hd := (hc i).hasFDerivAt.mul (hs i j).hasFDerivAt
    change HasFDerivAt (fun y=>X y i*nonlinearStress p q u v i j y) _ x at hd
    unfold coordinatePartial
    rw [hd.fderiv]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    ring
  have hj (j : Fin 2) :
      coordinatePartial (vectorNonlinearStress p q u v X j) j x=
        ∑i : Fin 2,(coordinatePartial (fun y=>X y i) j x*nonlinearStress p q u v i j x+
          X x i*coordinatePartial (nonlinearStress p q u v i j) j x) := by
    unfold vectorNonlinearStress
    simp only [Fin.sum_univ_two]
    have hd0 := (hc 0).mul (hs 0 j)
    have hd1 := (hc 1).mul (hs 1 j)
    have hadd : coordinatePartial (fun y=>X y 0*nonlinearStress p q u v 0 j y+
        X y 1*nonlinearStress p q u v 1 j y) j x=
      coordinatePartial (fun y=>X y 0*nonlinearStress p q u v 0 j y) j x+
      coordinatePartial (fun y=>X y 1*nonlinearStress p q u v 1 j y) j x := by
      unfold coordinatePartial
      exact congrArg (fun L:Plane→L[ℝ] ℝ=>L (EuclideanSpace.single j 1)) (fderiv_fun_add hd0 hd1)
    rw [hadd,ht,ht]
  have hrow (i : Fin 2) : (∑j : Fin 2,coordinatePartial (nonlinearStress p q u v i j) j x)=0 := by
    simpa only [add_zero,neg_zero,zero_mul] using nonlinearStress_divergence hp hq hu hv
      (W:=0) (by simpa only [add_zero] using hpu) (by simpa only [add_zero] using hpv) i
  simp_rw [hj]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,hrow,mul_zero,add_zero]
  exact conformal_stress_contraction (hX.differentiableAt one_ne_zero) hCR

end PlanarArxiv.BoundaryFlux
