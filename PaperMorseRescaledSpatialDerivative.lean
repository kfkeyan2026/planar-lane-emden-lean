import PaperMorseTranslationMoments
import PaperMorseSelectedCoefficient
import PaperConstructionSelectedPathLimits

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric RadialShooting
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary GroundStateEnergy RadialPower RadialPower.ProjectionCell
open RadialPower.Matching RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem normalized_spatial_derivative (w W:E→ℝ) (ξ y v:E) (p δ A:ℝ)
    (hw:DifferentiableAt ℝ w (ξ+δ • y)) (hW:DifferentiableAt ℝ W y) (hA:A≠0):
    p*δ*fderiv ℝ w (ξ+δ • y) v=
      A*((fderiv ℝ (fun z:E=>p*(w (ξ+δ • z)/A-1)-W z) y) v+fderiv ℝ W y v):=by
  have ha:HasFDerivAt (fun z:E=>ξ+δ • z) (δ • ContinuousLinearMap.id ℝ E) y:=
    ((hasFDerivAt_id y).const_smul δ).const_add ξ
  have h:=((((hw.hasFDerivAt.comp y ha).mul_const A⁻¹).sub_const 1).const_mul p).sub hW.hasFDerivAt
  simp only [div_eq_mul_inv]
  erw [h.fderiv]
  simp only [sub_apply,_root_.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,map_smul,sub_add_cancel]
  field_simp [hA]

variable {N:ℕ} {Ω:Set E} {ho:IsOpen Ω} {hb:Bornology.IsBounded Ω}
  {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg m η M Cc P:ℝ}
  {χ:ℝ→ℝ} {K:Set (Fin N→E)}
  {A:(p:ℝ)→P≤p→ActualReducedFamily ho hb hg k₀ k₁ ρ H Cg m η M Cc p χ K}
  {Ξ:(p:ℝ)→P≤p→Icc k₀ k₁→K}

theorem SelectedInnerScale.scalar_spatial_derivative_limit (h:SelectedInnerScale A Ξ)
    {p:ℕ→ℝ} (hp:∀n,P≤p n) (hpt:Tendsto p atTop atTop)
    (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1) (i:Fin N) (v:E)
    (hreg:∀n x,x∈Ω→DifferentiableAt ℝ ((A (p n) (hp n)).correctedU (κ,Ξ (p n) (hp n) κ)) x):
    let w:=fun n=>(A (p n) (hp n)).correctedU (κ,Ξ (p n) (hp n) κ)
    let ξ:=fun n=>(Ξ (p n) (hp n) κ:Fin N→E) i
    let L:=fun n=>p n*concentrationRate κ+(((A (p n) (hp n)).d (κ,Ξ (p n) (hp n) κ)).z i).1
    let δ:=fun n=>Real.exp (-L n)
    ∀R:ℝ,TendstoUniformlyOn (fun n y=>p n*δ n*fderiv ℝ (w n) (ξ n+δ n • y) v)
      (fun y=>Real.exp (1/2)*translationMode v y) atTop (closedBall 0 R):=by
  intro w ξ L δ R
  let b:=globalSolution (massRatioParameter globalSolution κ)
  let W:=fun y:E=>equalProfile ‖y‖
  have hbW:(fun y:E=>b.u ‖y‖)=W:=by
    funext y;dsimp only [W,b]
    rw [hκ,BoundedGap.actual_shape_at_one,(BoundedGap.actual_symmetric_profile (norm_nonneg y)).1]
  have hW:Differentiable ℝ W:=by
    rw [←hbW];exact b.toPlanarEntire.smooth_u.differentiable (by norm_num)
  have hbpoint (y:E):(globalSolution (massRatioParameter globalSolution (κ:ℝ))).u ‖y‖=W y:=congrFun hbW y
  let amp n:=amplitudeU (p n) ((κ:ℝ)*p n) (L n)
  let err n:=fun y:E=>p n*(w n (ξ n+δ n • y)/amp n-1)-W y
  have htκ:Tendsto (fun _:ℕ=>(κ:ℝ)) atTop (𝓝 1):=hκ ▸ tendsto_const_nhds
  have hamp:Tendsto amp atTop (𝓝 (Real.exp (1/2))):=by
    simpa only [amp,L,one_add_one_eq_two] using (h.path_scales hp hpt (fun _=>κ) htκ zero_lt_one i).2.1
  let S:=max R 1
  have hS:0<S:=zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨Q,C,_,_,hcore⟩:=h.inner_C2 S hS
  have bounds:∀ᶠn in atTop,∀y∈closedBall (0:E) R,
      ‖fderiv ℝ (err n) y‖≤C/p n ∧ ξ n+δ n • y∈Ω:=by
    filter_upwards [hpt.eventually_ge_atTop Q] with n hn y hy
    have hbox: y∈closedBall (0:E) S:=closedBall_subset_closedBall (le_max_left _ _) hy
    have hrec:=hcore (p n) (hp n) hn κ i
    have he:=hrec.2.2.2 y hbox 1 (by norm_num)
    simp only [norm_iteratedFDeriv_one] at he
    refine ⟨?_,hrec.1 ((closedBall_subset_ball (by linarith : S<2*S)) hbox)⟩
    have h:= (le_add_of_nonneg_right (norm_nonneg _)).trans he
    simpa only [err,w,ξ,L,δ,amp,b,hbpoint,hκ,one_mul] using h
  have hscale:Tendsto (fun n=>|amp n| * (C/p n*‖v‖)+|amp n-Real.exp (1/2)| * ‖v‖) atTop (𝓝 0):=by
    simpa only [mul_zero,zero_mul,sub_self,abs_zero,add_zero] using
      (hamp.abs.mul ((hpt.const_div_atTop C).mul_const ‖v‖)).add ((hamp.sub_const (Real.exp (1/2))).abs.mul_const ‖v‖)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [bounds,hscale.eventually (gt_mem_nhds hε)] with n hn hs y hy
  have hA:0<amp n:=(h.exact_scales (p n) (hp n) κ i).2.1
  have hd:=normalized_spatial_derivative (w n) W (ξ n) y v (p n) (δ n) (amp n)
    (hreg n _ (hn y hy).2) (hW y) hA.ne'
  have hE:|fderiv ℝ (err n) y v|≤C/p n*‖v‖:=
    ((fderiv ℝ (err n) y).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hn y hy).1 (norm_nonneg v))
  rw [dist_comm,Real.dist_eq]
  change p n*δ n*fderiv ℝ (w n) (ξ n+δ n • y) v=amp n*(fderiv ℝ (err n) y v+translationMode v y) at hd
  rw [hd,show amp n*(_+translationMode v y)-Real.exp (1/2)*translationMode v y=
    amp n*fderiv ℝ (err n) y v+(amp n-Real.exp (1/2))*translationMode v y by ring]
  apply lt_of_le_of_lt ((abs_add_le _ _).trans ?_) hs
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hE (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (scalar_bubble_derivative_bound y v) (abs_nonneg _))

end PlanarArxiv.Construction
