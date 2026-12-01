import PaperAnnulusRobinMinimum

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary

def radialRobin {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x) (s:ℝ):ℝ:=
  logRobin hr hrb hg (Real.log (s/b))

private theorem deriv_log_ratio {b s:ℝ} (hb:0<b) (hs:0 < s) :
    HasDerivAt (fun x=>Real.log (x/b)) s⁻¹ s := by
  have h:= (Real.hasDerivAt_log (div_pos hs hb).ne').comp s ((hasDerivAt_id s).div_const b)
  apply h.congr_deriv
  field_simp

theorem radialRobin_deriv {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x) {s:ℝ} (hs:s∈Ioo r b):
    deriv (radialRobin hr hrb hg) s=deriv (logRobin hr hrb hg) (Real.log (s/b))*s⁻¹ := by
  exact (((logRobin_C2 hr hrb hg (logRadius_mem hr hs.1 hs.2)).differentiableAt (by norm_num)).hasDerivAt.comp
    s (deriv_log_ratio (hr.trans hrb) (hr.trans hs.1))).deriv

theorem radialRobin_second_at_critical {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x) {s:ℝ} (hs:s∈Ioo r b)
    (hz:deriv (logRobin hr hrb hg) (Real.log (s/b))=0):
    deriv (deriv (radialRobin hr hrb hg)) s=deriv (deriv (logRobin hr hrb hg)) (Real.log (s/b))*(s⁻¹)^2 := by
  let f:=logRobin hr hrb hg
  have hC:ContDiffOn ℝ 2 f (Ioo (Real.log (r/b)) 0):=fun x hx=>(logRobin_C2 hr hrb hg hx).contDiffWithinAt
  have hD:ContDiffOn ℝ 1 (deriv f) (Ioo (Real.log (r/b)) 0):=hC.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hu:=logRadius_mem hr hs.1 hs.2
  have hf:=((hD _ hu).contDiffAt (isOpen_Ioo.mem_nhds hu)).differentiableAt (by norm_num)
  have hlog:=deriv_log_ratio (hr.trans hrb) (hr.trans hs.1)
  have h:=(hf.hasDerivAt.comp s hlog).fun_mul (hasDerivAt_inv (hr.trans hs.1).ne')
  have he:deriv (radialRobin hr hrb hg)=ᶠ[𝓝 s](fun x=>deriv f (Real.log (x/b))*x⁻¹):=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) (fun x hx=>radialRobin_deriv hr hrb hg hx)
  rw [he.deriv_eq]
  change deriv (fun x=>(deriv f ∘ fun y=>Real.log (y/b)) x*x⁻¹) s=_
  rw [h.deriv]
  change deriv f (Real.log (s/b))=0 at hz
  simp only [Function.comp_apply,hz,zero_mul,add_zero]
  ring

/-- The physical Robin profile has exactly one critical radius in the
original annulus, and that critical point is a nondegenerate minimum in
the radial variable. -/
theorem annulus_unique_critical_radius {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x) :
    let D:=annulusDomain r b hr hrb
    let R:=radialRobin hr hrb hg
    ∃s∈Ioo r b,deriv R s=0 ∧ 0<deriv (deriv R) s ∧
      (∀t∈Ioo r b,deriv R t=0↔t=s) ∧
      ∀x∈D.region,IsLeast (Perron.robinValue D hg '' D.region) (Perron.robinValue D hg x) ↔ ‖x‖=s := by
  intro D R
  obtain ⟨u,hu,hz,hpos,hcrit,hmin⟩:=annulus_unique_log_radius hr hrb hg
  have hb:=hr.trans hrb
  let s:=b*Real.exp u
  have hs:s∈Ioo r b:=by
    have hh:=positiveRay_mem hr hrb hu
    change r<‖positiveRay b u‖ ∧ ‖positiveRay b u‖<b at hh
    simpa only [s,mem_Ioo,positiveRay_norm hb] using hh
  have hl:Real.log (s/b)=u:=by simp only [s,mul_div_cancel_left₀ _ hb.ne',Real.log_exp]
  have hiff (t:ℝ) (ht:t∈Ioo r b):Real.log (t/b)=u ↔ t=s := by
    refine ⟨fun h=>?_,fun e=>e ▸ hl⟩
    have :=congrArg Real.exp h
    rw [Real.exp_log (div_pos (hr.trans ht.1) hb)] at this
    simpa only [s,mul_comm] using (div_eq_iff hb.ne').mp this
  refine ⟨s,hs,?_,?_,?_,?_⟩
  · rw [show deriv R s=_ from radialRobin_deriv hr hrb hg hs,hl,hz,zero_mul]
  · rw [show deriv (deriv R) s=_ from radialRobin_second_at_critical hr hrb hg hs (by rwa [hl]),hl]
    exact mul_pos hpos (sq_pos_of_pos (inv_pos.mpr (hr.trans hs.1)))
  · intro t ht
    rw [show deriv R t=_ from radialRobin_deriv hr hrb hg ht,
      mul_eq_zero,or_iff_left (inv_ne_zero (hr.trans ht.1).ne'),hcrit _ (logRadius_mem hr ht.1 ht.2),hiff t ht]
  · intro x hx
    exact (hmin x hx).trans (hiff ‖x‖ hx)

end PlanarArxiv.AnnularGreen
