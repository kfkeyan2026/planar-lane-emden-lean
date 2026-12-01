import PaperSpherePolynomial
import RadialLaplacian

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace PlanarArxiv.MorseSphere
open OAI.CKSSphericalHarmonics
local notation "E" => EuclideanSpace ℝ (Fin 2)

def stereoDenom (x:E) : ℝ := 1+‖x‖^2
def stereoRecip (x:E) : ℝ := (stereoDenom x)⁻¹
def stereoCoordinate (i:Fin 3) (x:E) : ℝ :=
  ![2*x 0*stereoRecip x,2*x 1*stereoRecip x,1-2*stereoRecip x] i
def stereoVector (x:E) : Ambient := WithLp.toLp 2 (fun i=>stereoCoordinate i x)

theorem stereoDenom_pos (x:E) : 0<stereoDenom x := by
  dsimp only [stereoDenom]
  positivity

theorem stereoDenom_smooth : ContDiff ℝ ⊤ stereoDenom :=
  contDiff_const.add (contDiff_norm_sq ℝ)

theorem stereoRecip_smooth : ContDiff ℝ ⊤ stereoRecip :=
  stereoDenom_smooth.inv (fun x=>(stereoDenom_pos x).ne')

theorem stereoCoordinate_smooth (i:Fin 3) : ContDiff ℝ ⊤ (stereoCoordinate i) := by
  fin_cases i
  · exact (contDiff_const.mul (EuclideanSpace.proj 0).contDiff).mul stereoRecip_smooth
  · exact (contDiff_const.mul (EuclideanSpace.proj 1).contDiff).mul stereoRecip_smooth
  · exact contDiff_const.sub (contDiff_const.mul stereoRecip_smooth)

theorem stereoRecip_fderiv (x v:E) :
    fderiv ℝ stereoRecip x v = -2*⟪x,v⟫_ℝ/(stereoDenom x)^2 := by
  have hq:HasFDerivAt stereoDenom ((2:ℝ) • innerSL ℝ x) x:=by
    convert! ((hasFDerivAt_id x).norm_sq).const_add 1 using 1
    ext w
    simp [id_eq,ContinuousLinearMap.comp_id]
  have hh:HasFDerivAt stereoRecip
      (-((stereoDenom x)^2)⁻¹ • ((2:ℝ) • innerSL ℝ x)) x:=
    (hasDerivAt_inv (stereoDenom_pos x).ne').comp_hasFDerivAt x hq
  rw [hh.fderiv]
  simp only [_root_.smul_apply,smul_eq_mul,innerSL_apply_apply]
  ring

theorem stereoCoordinate_fderiv (x v:E) (i:Fin 3) :
    fderiv ℝ (stereoCoordinate i) x v =
      ![2*v 0*stereoRecip x-4*x 0*⟪x,v⟫_ℝ/(stereoDenom x)^2,
        2*v 1*stereoRecip x-4*x 1*⟪x,v⟫_ℝ/(stereoDenom x)^2,
        4*⟪x,v⟫_ℝ/(stereoDenom x)^2] i := by
  have ht:=stereoRecip_smooth.differentiable (by norm_num)
  fin_cases i
  · change fderiv ℝ (fun y:E=>2*(EuclideanSpace.proj 0) y*stereoRecip y) x v=
      2*v 0*stereoRecip x-4*x 0*⟪x,v⟫_ℝ/(stereoDenom x)^2
    rw [fderiv_fun_mul ((EuclideanSpace.proj 0).differentiableAt.const_mul 2) (ht x),
      fderiv_const_mul (EuclideanSpace.proj (𝕜:=ℝ) (i:=(0:Fin 2))).differentiableAt,
      (EuclideanSpace.proj (𝕜:=ℝ) (i:=(0:Fin 2))).fderiv]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,PiLp.proj_apply]
    rw [stereoRecip_fderiv]
    ring
  · change fderiv ℝ (fun y:E=>2*(EuclideanSpace.proj 1) y*stereoRecip y) x v=
      2*v 1*stereoRecip x-4*x 1*⟪x,v⟫_ℝ/(stereoDenom x)^2
    rw [fderiv_fun_mul ((EuclideanSpace.proj 1).differentiableAt.const_mul 2) (ht x),
      fderiv_const_mul (EuclideanSpace.proj (𝕜:=ℝ) (i:=(1:Fin 2))).differentiableAt,
      (EuclideanSpace.proj (𝕜:=ℝ) (i:=(1:Fin 2))).fderiv]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,PiLp.proj_apply]
    rw [stereoRecip_fderiv]
    ring
  · change fderiv ℝ (fun y:E=>1-2*stereoRecip y) x v=4*⟪x,v⟫_ℝ/(stereoDenom x)^2
    rw [fderiv_const_sub 1,fderiv_const_mul (ht x)]
    simp only [_root_.neg_apply,_root_.smul_apply,smul_eq_mul]
    rw [stereoRecip_fderiv]
    ring

theorem stereoVector_norm (x:E) : ‖stereoVector x‖=1 := by
  have hx:‖x‖^2=(x 0)^2+(x 1)^2:=by
    simpa only [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq x
  have hn:=EuclideanSpace.real_norm_sq_eq (stereoVector x)
  rw [Fin.sum_univ_three] at hn
  change ‖stereoVector x‖^2=
    (2*x 0*stereoRecip x)^2+(2*x 1*stereoRecip x)^2+(1-2*stereoRecip x)^2 at hn
  have hs:(2*x 0*stereoRecip x)^2+(2*x 1*stereoRecip x)^2+(1-2*stereoRecip x)^2=1:=by
    dsimp only [stereoRecip,stereoDenom]
    field_simp [(stereoDenom_pos x).ne']
    rw [hx]
    ring
  rw [hs] at hn
  nlinarith [norm_nonneg (stereoVector x)]

def stereoSphere (x:E) : Sphere := ⟨stereoVector x,by
  simpa only [Metric.mem_sphere,dist_zero_right] using stereoVector_norm x⟩

theorem stereoSphere_coordinate (i:Fin 3) (x:E) :
    (stereoSphere x).val i=stereoCoordinate i x := rfl

theorem stereoSphere_ne_north (x:E) : (stereoSphere x).val 2≠1 := by
  rw [stereoSphere_coordinate]
  change 1-2*stereoRecip x≠1
  have hp:0<stereoRecip x:=inv_pos.mpr (stereoDenom_pos x)
  linarith

theorem stereoSphere_inverse_coordinate (x:E) (i:Fin 2) :
    (stereoSphere x).val i.castSucc/(1-(stereoSphere x).val 2)=x i := by
  fin_cases i
  · change 2*x 0*stereoRecip x/(1-(1-2*stereoRecip x))=x 0
    have ht:stereoRecip x≠0:=inv_ne_zero (stereoDenom_pos x).ne'
    rw [show 1-(1-2*stereoRecip x)=2*stereoRecip x by ring]
    field_simp [ht]
  · change 2*x 1*stereoRecip x/(1-(1-2*stereoRecip x))=x 1
    have ht:stereoRecip x≠0:=inv_ne_zero (stereoDenom_pos x).ne'
    rw [show 1-(1-2*stereoRecip x)=2*stereoRecip x by ring]
    field_simp [ht]

end PlanarArxiv.MorseSphere
