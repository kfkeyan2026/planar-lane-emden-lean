import PaperSphereStereoMetric
import PaperSphereHilbert

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace PlanarArxiv.MorseSphere
open OAI.CKSSphericalHarmonics MvPolynomial
local notation "E" => EuclideanSpace ℝ (Fin 2)

def stereoEval : Poly→ₐ[ℝ](E→ℝ) := aeval stereoCoordinate

@[simp] theorem stereoEval_X (i:Fin 3) : stereoEval (X i)=stereoCoordinate i :=
  aeval_X _ _

@[simp] theorem stereoEval_C (c:ℝ) : stereoEval (C c)=fun _=>c := by
  simp [stereoEval]
  rfl

theorem stereoEval_smooth (p:Poly) : ContDiff ℝ ⊤ (stereoEval p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [stereoEval_C]; exact contDiff_const
  | add p q hp hq =>
      rw [map_add]
      change ContDiff ℝ ⊤ (fun x=>stereoEval p x+stereoEval q x)
      exact hp.add hq
  | mul_X p i hp =>
      rw [map_mul,stereoEval_X]
      change ContDiff ℝ ⊤ (fun x=>stereoEval p x*stereoCoordinate i x)
      exact hp.mul (stereoCoordinate_smooth i)

theorem stereoEval_sphere (p:Poly) (x:E) :
    stereoEval p x=sphereEval p (stereoSphere x) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [stereoEval,sphereEval]
  | add p q hp hq => simp only [map_add,Pi.add_apply,ContinuousMap.add_apply,hp,hq]
  | mul_X p i hp => simp only [map_mul,Pi.mul_apply,ContinuousMap.mul_apply,
      stereoEval_X,sphereEval_X,hp]; rfl

theorem stereoEval_radiusSq : stereoEval radiusSq=1 := by
  funext x
  rw [stereoEval_sphere,sphereEval_radiusSq]
  rfl

theorem stereoEval_hasFDerivAt (p:Poly) (x:E) :
    HasFDerivAt (stereoEval p)
      (∑i:Fin 3,stereoEval (pderiv i p) x • fderiv ℝ (stereoCoordinate i) x) x := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      simp only [pderiv_C,map_zero,Pi.zero_apply,zero_smul,Finset.sum_const_zero,stereoEval_C]
      exact hasFDerivAt_const c x
  | add p q hp hq =>
      simp only [map_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]
      exact hp.add hq
  | mul_X p j hp =>
      have hj:=((stereoCoordinate_smooth j).differentiable (by norm_num) x).hasFDerivAt
      convert! hp.mul hj using 1
      · simp only [map_mul,stereoEval_X]
      · ext v
        simp only [pderiv_mul,map_add,map_mul,stereoEval_X,Pi.add_apply,Pi.mul_apply,
          _root_.sum_apply,_root_.smul_apply,smul_eq_mul,_root_.add_apply]
        fin_cases j <;> simp [Fin.sum_univ_three,pderiv_X] <;> ring

theorem stereoEval_gradient_coordinate (p:Poly) (j:Fin 3) (x:E) :
    fderiv ℝ (stereoEval p) x (gradient (stereoCoordinate j) x)=
      (4/(stereoDenom x)^2)*(stereoEval (pderiv j p) x-
        stereoCoordinate j x*stereoEval (euler p) x) := by
  rw [(stereoEval_hasFDerivAt p x).fderiv]
  simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  simp_rw [←inner_gradient_left,stereoCoordinate_gradient_inner]
  simp only [euler_apply,map_sum,map_mul,stereoEval_X,Finset.sum_apply,Pi.mul_apply]
  fin_cases j <;> simp [Fin.sum_univ_three] <;> ring

theorem angularLaplacian_mul_X (p:Poly) (j:Fin 3) :
    angularLaplacian (p*X j)=X j*angularLaplacian p-2*X j*p+
      2*(radiusSq*pderiv j p-X j*euler p) := by
  simp only [angularLaplacian_apply,rotation_casimir]
  rw [mul_comm p (X j),laplacian_X_mul]
  simp only [Derivation.leibniz,smul_eq_mul,map_add]
  fin_cases j <;> simp [euler_apply,pderiv_X,Fin.sum_univ_three] <;> ring

/-- The true Euclidean Laplacian of every polynomial pulled back through
the actual stereographic map. No differential identity is supplied as an
assumption. -/
theorem stereoEval_laplacian (p:Poly) (x:E) :
    Laplacian.laplacian (stereoEval p) x=
      (4/(stereoDenom x)^2)*stereoEval (angularLaplacian p) x := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      simp [angularLaplacian_apply,OAI.CKSSphericalHarmonics.rotation_apply]
      change Laplacian.laplacian (fun _:E=>c) x=0
      simp
  | add p q hp hq =>
      rw [map_add,((stereoEval_smooth p).contDiffAt.of_le (by norm_num)).laplacian_add
        ((stereoEval_smooth q).contDiffAt.of_le (by norm_num)),hp,hq]
      simp only [map_add,Pi.add_apply]
      ring
  | mul_X p j hp =>
      have hs:ContDiffAt ℝ 2 (stereoEval p) x:=(stereoEval_smooth p).contDiffAt.of_le (by norm_num)
      have hj:ContDiffAt ℝ 2 (stereoCoordinate j) x:=(stereoCoordinate_smooth j).contDiffAt.of_le (by norm_num)
      rw [map_mul,stereoEval_X]
      have hh:=hj.laplacian_fun_smul hs
      have he:(stereoEval p*stereoCoordinate j)=(fun y=>stereoCoordinate j y*stereoEval p y):=by funext y; exact mul_comm _ _
      rw [he]
      change Laplacian.laplacian (fun y=>stereoCoordinate j y*stereoEval p y) x=_ at hh
      rw [hh,hp,stereoCoordinate_laplacian,stereoEval_gradient_coordinate,
        angularLaplacian_mul_X]
      simp only [map_add,map_sub,map_mul,stereoEval_X,stereoEval_radiusSq,
        Pi.add_apply,Pi.sub_apply,Pi.mul_apply,map_ofNat,Pi.ofNat_apply]
      change stereoCoordinate j x*((4/stereoDenom x^2)*stereoEval (angularLaplacian p) x)+
        2*((4/stereoDenom x^2)*(stereoEval (pderiv j p) x-stereoCoordinate j x*stereoEval (euler p) x))+
        (-2*(4/stereoDenom x^2)*stereoCoordinate j x)*stereoEval p x=_
      ring

end PlanarArxiv.MorseSphere
