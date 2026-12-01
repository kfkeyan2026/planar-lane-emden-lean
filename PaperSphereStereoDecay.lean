import PaperSphereStereoPolynomial

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace PlanarArxiv.MorseSphere
open OAI.CKSSphericalHarmonics MvPolynomial
local notation "E" => EuclideanSpace ℝ (Fin 2)

def stereoNorth : Sphere := ⟨EuclideanSpace.single 2 1,by
  simp only [Metric.mem_sphere,dist_zero_right,PiLp.norm_single,norm_one]⟩

theorem stereo_north_distance_sq (x:E) :
    ‖(stereoSphere x).val-stereoNorth.val‖^2=4/stereoDenom x := by
  have hx:‖x‖^2=(x 0)^2+(x 1)^2:=by
    simpa only [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq x
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  change (2*x 0*stereoRecip x-0)^2+(2*x 1*stereoRecip x-0)^2+
    ((1-2*stereoRecip x)-1)^2=4/stereoDenom x
  dsimp only [stereoRecip,stereoDenom]
  field_simp [(stereoDenom_pos x).ne']
  rw [hx]
  ring

theorem stereo_north_distance_bound (x:E) :
    ‖(stereoSphere x).val-stereoNorth.val‖≤4/(1+‖x‖) := by
  have hd:=stereoDenom_pos x
  have hr:0<1+‖x‖:=by positivity
  have he:=stereo_north_distance_sq x
  have hs:4/stereoDenom x≤(4/(1+‖x‖))^2:=by
    rw [div_pow]
    apply (div_le_div_iff₀ hd (sq_pos_of_pos hr)).mpr
    dsimp only [stereoDenom]
    nlinarith [sq_nonneg (‖x‖-1)]
  have hh:‖(stereoSphere x).val-stereoNorth.val‖^2≤(4/(1+‖x‖))^2:=he.le.trans hs
  nlinarith [show 0<4/(1+‖x‖) by positivity]

theorem stereoCoordinate_decay (i:Fin 3) (x:E) :
    |stereoCoordinate i x-stereoNorth.val i|≤4/(1+‖x‖) := by
  have hh:=PiLp.norm_apply_le ((stereoSphere x).val-stereoNorth.val) i
  exact (show |stereoCoordinate i x-stereoNorth.val i|≤
    ‖(stereoSphere x).val-stereoNorth.val‖ by simpa only [Real.norm_eq_abs,PiLp.sub_apply,stereoSphere,stereoVector] using hh).trans
      (stereo_north_distance_bound x)

theorem stereoCoordinate_abs_le_one (i:Fin 3) (x:E) : |stereoCoordinate i x|≤1 := by
  have hh:=PiLp.norm_apply_le (stereoVector x) i
  rw [stereoVector_norm] at hh
  exact hh

theorem stereoCoordinate_derivative_decay (i:Fin 3) (x:E) :
    ‖fderiv ℝ (stereoCoordinate i) x‖≤4/(1+‖x‖)^2 := by
  have hd:=stereoDenom_pos x
  have he:=stereoCoordinate_gradient_norm_sq i x
  have hsq:‖gradient (stereoCoordinate i) x‖^2≤(2/stereoDenom x)^2:=by
    rw [he,div_pow]
    have hh:=mul_nonneg (show 0≤4/stereoDenom x^2 by positivity) (sq_nonneg (stereoCoordinate i x))
    norm_num only [Nat.reducePow]
    nlinarith
  have hfirst:‖fderiv ℝ (stereoCoordinate i) x‖≤2/stereoDenom x:=by
    have heq:‖gradient (stereoCoordinate i) x‖=‖fderiv ℝ (stereoCoordinate i) x‖:=by
      simp only [gradient,LinearIsometryEquiv.norm_map]
    rw [heq] at hsq
    nlinarith [show 0<2/stereoDenom x by positivity]
  apply hfirst.trans
  apply (div_le_div_iff₀ hd (by positivity : 0<(1+‖x‖)^2)).mpr
  dsimp only [stereoDenom]
  nlinarith [sq_nonneg (‖x‖-1)]

theorem stereoEval_value_decay (p:Poly) :
    ∃C:ℝ,0≤C ∧∀x:E,|stereoEval p x-sphereEval p stereoNorth|≤C/(1+‖x‖) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      refine ⟨0,le_rfl,?_⟩
      intro x
      simp [sphereEval]
  | add p q hp hq =>
      obtain ⟨C,hC,hp⟩:=hp
      obtain ⟨D,hD,hq⟩:=hq
      refine ⟨C+D,add_nonneg hC hD,?_⟩
      intro x
      simp only [map_add,Pi.add_apply,ContinuousMap.add_apply]
      have he:stereoEval p x+stereoEval q x-(sphereEval p stereoNorth+sphereEval q stereoNorth)=
          (stereoEval p x-sphereEval p stereoNorth)+(stereoEval q x-sphereEval q stereoNorth):=by ring
      rw [he,add_div]
      exact (abs_add_le _ _).trans (add_le_add (hp x) (hq x))
  | mul_X p i hp =>
      obtain ⟨C,hC,hp⟩:=hp
      refine ⟨C+4*|sphereEval p stereoNorth|,by positivity,?_⟩
      intro x
      simp only [map_mul,Pi.mul_apply,ContinuousMap.mul_apply,stereoEval_X,sphereEval_X]
      change |stereoEval p x*stereoCoordinate i x-sphereEval p stereoNorth*stereoNorth.val i|≤_
      have he:stereoEval p x*stereoCoordinate i x-sphereEval p stereoNorth*stereoNorth.val i=
          (stereoEval p x-sphereEval p stereoNorth)*stereoCoordinate i x+
          sphereEval p stereoNorth*(stereoCoordinate i x-stereoNorth.val i):=by ring
      rw [he]
      calc
        _≤|(stereoEval p x-sphereEval p stereoNorth)*stereoCoordinate i x|+
            |sphereEval p stereoNorth*(stereoCoordinate i x-stereoNorth.val i)|:=abs_add_le _ _
        _≤C/(1+‖x‖)*1+|sphereEval p stereoNorth| * (4/(1+‖x‖)):=by
          rw [abs_mul,abs_mul]
          exact add_le_add (mul_le_mul (hp x) (stereoCoordinate_abs_le_one i x) (abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left (stereoCoordinate_decay i x) (abs_nonneg _))
        _=(C+4*|sphereEval p stereoNorth|)/(1+‖x‖):=by ring

theorem stereoEval_derivative_decay (p:Poly) :
    ∃C:ℝ,0≤C ∧∀x:E,‖fderiv ℝ (stereoEval p) x‖≤C/(1+‖x‖)^2 := by
  let C:=∑i:Fin 3,‖sphereEval (pderiv i p)‖
  have hC:0≤C:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  refine ⟨4*C,mul_nonneg (by norm_num) hC,?_⟩
  intro x
  rw [(stereoEval_hasFDerivAt p x).fderiv]
  calc
    _≤∑i:Fin 3,‖stereoEval (pderiv i p) x • fderiv ℝ (stereoCoordinate i) x‖:=norm_sum_le _ _
    _≤∑i:Fin 3,‖sphereEval (pderiv i p)‖*(4/(1+‖x‖)^2):=by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,stereoEval_sphere]
      exact mul_le_mul ((sphereEval (pderiv i p)).norm_coe_le_norm _) (stereoCoordinate_derivative_decay i x)
        (norm_nonneg _) (norm_nonneg _)
    _=(4*C)/(1+‖x‖)^2:=by rw [←Finset.sum_mul]; dsimp only [C]; ring

end PlanarArxiv.MorseSphere
