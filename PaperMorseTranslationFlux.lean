import ReducedStressCoordinates
import PaperMorseScalarEigenfunction

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE RadialPower.ReducedEquations RadialPower.ProjectedLinear
local notation "E" => PlanarPDE.Plane

def translationStress (p:ℝ) (w e:E→ℝ) (i j:Fin 2) (x:E):ℝ:=
  coordinateCrossStress w e i j x + if i=j then w x ^ p * e x else 0

theorem translationStress_smooth {p:ℝ} {w e:E→ℝ} {x:E}
    (hw:ContDiffAt ℝ 2 w x) (he:ContDiffAt ℝ 2 e x) (hp:0<w x) (i j:Fin 2):
    ContDiffAt ℝ 1 (translationStress p w e i j) x:=by
  have hd:ContDiffAt ℝ 1 (fun y=>w y ^ p * e y) x:=
    ((hw.of_le (by norm_num)).rpow_const_of_ne hp.ne').mul (he.of_le (by norm_num))
  unfold translationStress
  by_cases h:i=j
  · simpa only [h,ite_true] using (coordinateCrossStress_contDiffAt hw he j j).add hd
  · simpa only [h,ite_false,add_zero] using coordinateCrossStress_contDiffAt hw he i j

theorem translationStress_div {p lam:ℝ} {w e:E→ℝ} {x:E}
    (hw:ContDiffAt ℝ 2 w x) (he:ContDiffAt ℝ 2 e x) (hp:0<w x)
    (hwP:-Laplacian.laplacian w x=w x^p)
    (heP:-Laplacian.laplacian e x=lam*(p*w x^(p-1)*e x)) (i:Fin 2):
    (∑j:Fin 2,coordinatePartial (translationStress p w e i j) j x)=
      (1-lam)*(p*w x^(p-1)*e x)*coordinatePartial w i x:=by
  let f:=fun y=>w y ^ p * e y
  have hdw:=hw.differentiableAt (by norm_num)
  have hde:=he.differentiableAt (by norm_num)
  have hd:=((Real.hasDerivAt_rpow_const (p:=p) (Or.inl hp.ne')).comp_hasFDerivAt x hdw.hasFDerivAt).mul hde.hasFDerivAt
  have hj (j:Fin 2):coordinatePartial (translationStress p w e i j) j x=
      coordinatePartial (coordinateCrossStress w e i j) j x+
      if i=j then coordinatePartial f j x else 0:=by
    unfold translationStress coordinatePartial
    by_cases h:i=j
    · simp only [h,ite_true]
      exact congrArg (fun T:E→L[ℝ] ℝ=>T (EuclideanSpace.single j 1)) (fderiv_fun_add
        ((coordinateCrossStress_contDiffAt hw he j j).differentiableAt (by norm_num)) hd.differentiableAt)
    · simp only [h,ite_false,add_zero]
  simp_rw [hj]
  rw [Finset.sum_add_distrib,coordinateCrossStress_divergence hw he]
  have hf:coordinatePartial f i x=w x^p*coordinatePartial e i x+
      e x*(p*w x^(p-1)*coordinatePartial w i x):=by
    unfold coordinatePartial
    change (fderiv ℝ (fun y=>w y ^ p * e y) x) _=_
    erw [hd.fderiv]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,Function.comp_apply]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [hf,show Laplacian.laplacian w x= -(w x ^ p) by linarith,
    show Laplacian.laplacian e x= -(lam*(p*w x^(p-1)*e x)) by linarith]
  ring

/-- The finite-exponent mixed translation flux of the scalar solution and
its weighted eigenfunction, on an arbitrary interior physical disk. -/
theorem spectral_translation_pohozaev {p lam:ℝ} {w e:E→ℝ} {ξ:E} {R:ℝ} (hR:0<R)
    (hw:∀x∈Metric.closedBall ξ R,ContDiffAt ℝ 2 w x)
    (he:∀x∈Metric.closedBall ξ R,ContDiffAt ℝ 2 e x)
    (hpos:∀x∈Metric.closedBall ξ R,0<w x)
    (hwP:∀x∈Metric.closedBall ξ R,-Laplacian.laplacian w x=w x^p)
    (heP:∀x∈Metric.closedBall ξ R,-Laplacian.laplacian e x=lam*(p*w x^(p-1)*e x))
    (i:Fin 2):
    (∫θ in -Real.pi..Real.pi,R*(translationStress p w e i 0 (physicalCircle ξ R θ)*Real.cos θ+
      translationStress p w e i 1 (physicalCircle ξ R θ)*Real.sin θ))=
      (1-lam)*(∫x in Metric.closedBall ξ R,(p*w x^(p-1)*e x)*coordinatePartial w i x):=by
  rw [←physical_disk_divergence hR (fun x hx=>translationStress_smooth (hw x hx) (he x hx) (hpos x hx) i 0)
    (fun x hx=>translationStress_smooth (hw x hx) (he x hx) (hpos x hx) i 1),←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro x hx
  simpa only [Fin.sum_univ_two,coordinatePartial,mul_assoc] using
    translationStress_div (hw x hx) (he x hx) (hpos x hx) (hwP x hx) (heP x hx) i

end PlanarArxiv.GroundStateEnergy
