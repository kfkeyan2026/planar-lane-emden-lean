import NonlinearInteriorClassicalHolder
import LinearRigidSobolevNorm
import LinearLocalRescaling
import ProjectionClassicalReturnEstimate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal BigOperators
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem HasActualW22Bound.comp_rigid {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℝ} {D : ℝ} (hf : HasActualW22Bound f Ω D)
    (e : E ≃ₗᵢ[ℝ] E) (a : E) :
    HasActualW22Bound (f ∘ Rigid.chart e a) ((Rigid.chart e a) ⁻¹' Ω) (4*D) := by
  obtain ⟨w,wd,hw⟩ := hf
  obtain ⟨v,hv⟩ := Rigid.memW2_comp_chart e a ⟨w,fun i=>(wd i).memW1p⟩
  let vd := fun i => (hv i).someWitness
  exact ⟨v,vd,(Rigid.chart_w22Size_le e a hΩ w wd v vd).trans
    (mul_le_mul_of_nonneg_left hw (by norm_num))⟩

/-- Quantitative actual C2-Holder control on a centered closed ball. The
only source regularity is its genuine W22 size; the same function and
its actual within derivatives are retained by the rigid coordinate return. -/
theorem centered_interior_holder_of_source_w22 {R q : ℝ} (hR : 0<R) (hq : 2<q) :
    ∃ C : ℝ,0<C ∧ ∀ (u F : E → ℝ) (a D : ℝ),
      ContDiffOn ℝ 2 u (ball 0 (384*R)) → ContDiffOn ℝ 2 F (ball 0 (384*R)) →
      0≤a → (∀x∈ball (0:E) (384*R),|u x|≤a ∧ ‖fderiv ℝ u x‖≤a ∧
        |Laplacian.laplacian u x|≤a) →
      HasActualW22Bound F (ball 0 (384*R)) D →
      (∀x∈ball (0:E) (384*R),-Laplacian.laplacian u x=F x) →
      ActualC2HolderBound (1-2/q) (closedBall 0 R) u (C*(a+D)) := by
  let S : ℝ := 128*R
  let c : E := EuclideanSpace.single 1 (4*S)
  let T : E ≃ₜ E := Rigid.chart (LinearIsometryEquiv.refl ℝ E) (-c)
  have hS : 0<S := by dsimp [S]; positivity
  have hc : c 1=4*S := by simp [c]
  have hT (x:E) : T x=x-c := by simp [T,sub_eq_add_neg]
  have hball : ball c (3*S) ⊆ UpperHalfPlane := by
    intro x hx
    have hn := PiLp.norm_apply_le (x-c) (1:Fin 2)
    have hd : ‖x-c‖<3*S := by simpa only [mem_ball,dist_eq_norm] using hx
    have hco : |x 1-4*S|≤‖x-c‖ := by simpa only [PiLp.sub_apply,hc,Real.norm_eq_abs] using hn
    change 0<x 1
    have hh := (abs_le.mp hco).1
    linarith
  have hmap : MapsTo T (ball c (3*S)) (ball (0:E) (384*R)) := by
    intro x hx
    simpa only [hT,mem_ball,dist_eq_norm,sub_zero,S,show 3*(128*R)=384*R by ring] using hx
  have hpre : T ⁻¹' ball (0:E) (384*R)=ball c (3*S) := by
    ext x
    simp only [mem_preimage,hT,mem_ball,dist_eq_norm,sub_zero,S]
    ring_nf
  have hr : S/128=R := by dsimp [S]; ring
  obtain ⟨CH,hCH,hHolder⟩ := interior_classical_holder_of_source_w22 hS hq hball
  obtain ⟨CT,hCT,hReturn⟩ := classical_halfBall_return_uniform T
    (Rigid.chart_contDiff _ _) (Rigid.chart_symm_contDiff _ _) (by rw [hc]; positivity) hR hq
  have hclosed : closedBall c R ⊆ {x:E|0≤x 1} := by
    intro x hx
    have hh : 0<x 1 := hball (closedBall_subset_ball (by dsimp [S]; linarith : R<3*S) hx)
    exact hh.le
  have himage : T '' (closedBall c R∩{x:E|0≤x 1})=closedBall (0:E) R := by
    rw [inter_eq_left.mpr hclosed]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [hT,mem_closedBall,dist_eq_norm,sub_zero] using hy
    · intro hx
      refine ⟨x+c,?_,?_⟩
      · simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_right,sub_zero] using hx
      · rw [hT]; abel
  refine ⟨4*CT*CH,by positivity,?_⟩
  intro u F a D hu hF ha hub hFW hEq
  have hD : 0≤D := by obtain ⟨w,wd,hw⟩:=hFW; exact (w22Size_nonneg w wd).trans hw
  have hLap (x:E) : Laplacian.laplacian (u∘T) x=Laplacian.laplacian u (T x) := by
    have hh := ProjectedLinear.laplacian_translate_rescale u (-c) (δ:=1) one_ne_zero x
    simpa only [one_smul,one_pow,one_mul,Function.comp_def,hT,sub_eq_add_neg,add_comm] using hh
  have hDer (x:E) : fderiv ℝ (u∘T) x=fderiv ℝ u (T x) := by
    simpa only [Function.comp_def,hT] using (fderiv_comp_sub (𝕜:=ℝ) (f:=u) (x:=x) c)
  have hwb : HasActualW22Bound (F∘T) (ball c (3*S)) (4*D) := by
    have hh := hFW.comp_rigid isOpen_ball (LinearIsometryEquiv.refl ℝ E) (-c)
    change HasActualW22Bound (F∘T) (T ⁻¹' ball (0:E) (384*R)) (4*D) at hh
    rwa [hpre] at hh
  have hbound := hHolder (u∘T) (F∘T) a (4*D)
    (hu.comp (Rigid.chart_contDiff _ _).contDiffOn hmap)
    (hF.comp (Rigid.chart_contDiff _ _).contDiffOn hmap) ha
    (by intro x hx; simpa only [Function.comp_apply,hLap,hDer] using hub _ (hmap hx))
    hwb (by intro x hx; rw [hLap]; exact hEq _ (hmap hx))
  rw [hr] at hbound
  have hh := hReturn (u∘T) (CH*(a+4*D)) (by positivity) hbound
  have hfun : (u∘T)∘T.symm=u := by funext x; simp only [Function.comp_apply,T.apply_symm_apply]
  rw [himage,hfun] at hh
  have hle : CT*(CH*(a+4*D))≤4*CT*CH*(a+D) := by
    nlinarith [mul_nonneg hCT.le (mul_nonneg hCH.le ha)]
  refine ⟨hh.1,?_,?_⟩
  · intro x hx
    obtain ⟨h0,h1,h2⟩ := hh.2.1 x hx
    exact ⟨h0.trans hle,h1.trans hle,h2.trans hle⟩
  · intro x hx y hy
    obtain ⟨h0,h1,h2⟩ := hh.2.2 x hx y hy
    have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (dist_nonneg : 0≤dist x y) (1-2/q))
    exact ⟨h0.trans hmul,h1.trans hmul,h2.trans hmul⟩

end RadialPower.Residual.Spatial



