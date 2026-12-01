import KnownEntireNormalization
import LinearPlaneKernelClassification

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory RadialShooting InnerProductSpace
open scoped Topology
namespace PlanarPDE.KnownEntire

theorem laplacian_dilate (f:Plane → ℝ) (hf:ContDiff ℝ 2 f) (t:ℝ) (x:Plane) :
    Laplacian.laplacian (fun y => f (t • y)) x=t^2*Laplacian.laplacian f (t • x) := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    iteratedFDeriv_comp_const_smul t hf,smul_apply,smul_eq_mul,
    Finset.mul_sum]

theorem laplacian_translate_dilate (f:Plane → ℝ) (hf:ContDiff ℝ 2 f)
    (c:Plane) (t:ℝ) (x:Plane) :
    Laplacian.laplacian (fun y => f (c+t • y)) x=t^2*Laplacian.laplacian f (c+t • x) := by
  have hh := laplacian_dilate (fun y => f (c+y)) (hf.comp (contDiff_const.add contDiff_id)) t x
  simpa only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,iteratedFDeriv_comp_add_left] using hh

theorem fderiv_affine_profile {u U:Plane → ℝ} (hU:ContDiff ℝ 2 U)
    (c:Plane) (t k:ℝ) (he:∀x,u x=U (t • (x-c))+k) (x w:Plane) :
    fderiv ℝ u x w=fderiv ℝ U (t • (x-c)) (t • w) := by
  have hmap : HasFDerivAt (fun y:Plane => t • (y-c))
      (t • ContinuousLinearMap.id ℝ Plane) x :=
    ((hasFDerivAt_id x).sub_const c).const_smul t
  have hh := ((hU.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.comp x hmap).add_const k
  rw [show u=(fun y => U (t • (y-c))+k) from funext he]
  exact congrArg (fun L:Plane →L[ℝ] ℝ => L w) hh.fderiv

/-- Transport the existing full canonical bounded-kernel theorem through
the true common dilation and translation of the original two fields. -/
theorem kernel_of_actual_normalization {u v f g:Plane → ℝ}
    (hf:ContDiff ℝ 2 f) (hg:ContDiff ℝ 2 g)
    (hPf:∀x,-Laplacian.laplacian f x=Real.exp (v x)*g x)
    (hPg:∀x,-Laplacian.laplacian g x=Real.exp (u x)*f x)
    (hb:∃M:ℝ,∀x,|f x|≤M ∧ |g x|≤M)
    {s t:ℝ} (hs:s∈finiteMassParameters globalSolution) (ht:0<t) (c:Plane)
    (he:∀x,u x=(globalSolution s).u (t*‖x-c‖)+2*Real.log t ∧
      v x=(globalSolution s).v (t*‖x-c‖)+2*Real.log t) :
    ∃a:ℝ,∃w:Plane,∀x:Plane,
      f x=a*(2+fderiv ℝ u x x)+fderiv ℝ u x w ∧
      g x=a*(2+fderiv ℝ v x x)+fderiv ℝ v x w := by
  let U : Plane → ℝ := fun x => (globalSolution s).u ‖x‖
  let V : Plane → ℝ := fun x => (globalSolution s).v ‖x‖
  have hU : ContDiff ℝ 2 U := (globalSolution s).toPlanarEntire.smooth_u
  have hV : ContDiff ℝ 2 V := (globalSolution s).toPlanarEntire.smooth_v
  have heU (x:Plane) : u x=U (t • (x-c))+2*Real.log t := by
    simpa only [U,norm_smul,Real.norm_eq_abs,abs_of_pos ht] using (he x).1
  have heV (x:Plane) : v x=V (t • (x-c))+2*Real.log t := by
    simpa only [V,norm_smul,Real.norm_eq_abs,abs_of_pos ht] using (he x).2
  let T : Plane → Plane := fun y => c+t⁻¹ • y
  have hTs : ContDiff ℝ 2 (fun y:Plane => t⁻¹ • y) := by
    exact (t⁻¹ • ContinuousLinearMap.id ℝ Plane).contDiff
  have hTc : ContDiff ℝ 2 T := contDiff_const.add hTs
  have hback (y:Plane) : t • (T y-c)=y := by
    dsimp only [T]
    rw [add_sub_cancel_left,smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
  have hforward (x:Plane) : T (t • (x-c))=x := by
    dsimp only [T]
    rw [smul_smul,inv_mul_cancel₀ ht.ne',one_smul,add_sub_cancel]
  have hEu (y:Plane) : Real.exp (u (T y))=Real.exp (U y)*t^2 := by
    rw [heU,hback,Real.exp_add,show 2*Real.log t=Real.log (t^2) by
      rw [Real.log_pow]; ring,Real.exp_log (sq_pos_of_pos ht)]
  have hEv (y:Plane) : Real.exp (v (T y))=Real.exp (V y)*t^2 := by
    rw [heV,hback,Real.exp_add,show 2*Real.log t=Real.log (t^2) by
      rw [Real.log_pow]; ring,Real.exp_log (sq_pos_of_pos ht)]
  have hpf (y:Plane) : -Laplacian.laplacian (f ∘ T) y=Real.exp (V y)*(g ∘ T) y := by
    change -Laplacian.laplacian (fun x => f (c+t⁻¹ • x)) y=_
    rw [laplacian_translate_dilate f hf,←mul_neg,hPf,hEv]
    change (t⁻¹)^2*(Real.exp (V y)*t^2*g (T y))=Real.exp (V y)*g (T y)
    field_simp [ht.ne']
  have hpg (y:Plane) : -Laplacian.laplacian (g ∘ T) y=Real.exp (U y)*(f ∘ T) y := by
    change -Laplacian.laplacian (fun x => g (c+t⁻¹ • x)) y=_
    rw [laplacian_translate_dilate g hg,←mul_neg,hPg,hEu]
    change (t⁻¹)^2*(Real.exp (U y)*t^2*f (T y))=Real.exp (U y)*f (T y)
    field_simp [ht.ne']
  obtain ⟨a,w,hw⟩ := RadialPower.LinearInverse.actual_plane_kernel_classification hs
    (hf.comp hTc) (hg.comp hTc) hpf hpg
    (by obtain ⟨M,hM⟩:=hb; exact ⟨M,fun y => hM (T y)⟩)
  refine ⟨a,t⁻¹ • w-a • c,fun x => ?_⟩
  have hh := hw (t • (x-c))
  change f (T (t • (x-c)))=a*(2+fderiv ℝ U (t • (x-c)) (t • (x-c)))+
      fderiv ℝ U (t • (x-c)) w ∧
    g (T (t • (x-c)))=a*(2+fderiv ℝ V (t • (x-c)) (t • (x-c)))+
      fderiv ℝ V (t • (x-c)) w at hh
  rw [hforward] at hh
  have hDu := fderiv_affine_profile hU c t (2*Real.log t) heU x (x-c)
  have hDv := fderiv_affine_profile hV c t (2*Real.log t) heV x (x-c)
  have hDuw := fderiv_affine_profile hU c t (2*Real.log t) heU x (t⁻¹ • w)
  have hDvw := fderiv_affine_profile hV c t (2*Real.log t) heV x (t⁻¹ • w)
  rw [smul_smul,mul_inv_cancel₀ ht.ne',one_smul] at hDuw hDvw
  rw [←hDu,←hDv,←hDuw,←hDvw] at hh
  simp only [map_sub,map_smul,smul_eq_mul] at hh ⊢
  constructor <;> linarith [hh.1,hh.2]

/-- The complete bounded classical kernel of the original finite-mass pair,
with the normalization and its finite-mass parameter supplied internally. -/
theorem actual_centered_kernel_classification {u v f g:Plane → ℝ}
    (hu:ContDiff ℝ 2 u) (hv:ContDiff ℝ 2 v)
    (hPu:∀x,-Laplacian.laplacian u x=Real.exp (v x))
    (hPv:∀x,-Laplacian.laplacian v x=Real.exp (u x))
    (hiu:Integrable (fun x => Real.exp (u x)))
    (hiv:Integrable (fun x => Real.exp (v x)))
    (c:Plane)
    (hrad:∀x y,‖x-c‖=‖y-c‖ → u x=u y ∧ v x=v y)
    (hf:ContDiff ℝ 2 f) (hg:ContDiff ℝ 2 g)
    (hPf:∀x,-Laplacian.laplacian f x=Real.exp (v x)*g x)
    (hPg:∀x,-Laplacian.laplacian g x=Real.exp (u x)*f x)
    (hb:∃M:ℝ,∀x,|f x|≤M ∧ |g x|≤M) :
    ∃a:ℝ,∃w:Plane,∀x:Plane,
      f x=a*(2+fderiv ℝ u x x)+fderiv ℝ u x w ∧
      g x=a*(2+fderiv ℝ v x x)+fderiv ℝ v x w := by
  obtain ⟨s,hs,_,t,ht,_,_,_,he⟩ :=
    actual_centered_normalization hu hv hPu hPv hiu hiv c hrad
  exact kernel_of_actual_normalization hf hg hPf hPg hb hs ht c he

end PlanarPDE.KnownEntire
