import PaperAnnulusCriticalRadius

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary

theorem radialRobin_C2 {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x):
    ContDiffOn ℝ 2 (radialRobin hr hrb hg) (Ioo r b):=by
  intro s hs
  have hlog:ContDiffAt ℝ 2 (fun t:ℝ=>Real.log (t/b)) s:=
    (Real.contDiffAt_log.mpr (div_pos (hr.trans hs.1) (hr.trans hrb)).ne').comp s
      (contDiffAt_id.div_const b)
  exact ((logRobin_C2 hr hrb hg (logRadius_mem hr hs.1 hs.2)).comp s hlog).contDiffWithinAt

/-- A fixed two-sided neighborhood of the unique physical critical radius
on which the radial Hessian has a uniform positive lower bound. -/
theorem critical_radial_bracket {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x):
    let R:=radialRobin hr hrb hg
    ∃s u v d:ℝ,r<u ∧ u<s ∧ s<v ∧ v<b ∧ 0<d ∧ deriv R s=0 ∧
      (∀t∈Ioo r b,deriv R t=0 ↔ t=s) ∧ deriv R u<0 ∧ 0<deriv R v ∧
      ∀t∈Icc u v,d ≤ deriv (deriv R) t:=by
  intro R
  obtain ⟨s,hs,hz,hpos,huniq,_⟩:=annulus_unique_critical_radius hr hrb hg
  have hR:ContDiffOn ℝ 2 R (Ioo r b):=radialRobin_C2 hr hrb hg
  have hD:ContDiffOn ℝ 1 (deriv R) (Ioo r b):=hR.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hDD:ContDiffOn ℝ 0 (deriv (deriv R)) (Ioo r b):=hD.deriv_of_isOpen isOpen_Ioo (by norm_num)
  let d:=deriv (deriv R) s/2
  have hd:0<d:=half_pos hpos
  have hsmall:d<deriv (deriv R) s:=half_lt_self hpos
  have hn:∀ᶠt in 𝓝 s,t∈Ioo r b ∧ d<deriv (deriv R) t:=
    (show ∀ᶠt in 𝓝 s,t∈Ioo r b from isOpen_Ioo.mem_nhds hs).and (((hDD s hs).contDiffAt (isOpen_Ioo.mem_nhds hs)).continuousAt.eventually
      (lt_mem_nhds hsmall))
  obtain ⟨e,he,hball⟩:=Metric.mem_nhds_iff.mp hn
  let u:=s-e/2
  let v:=s+e/2
  have hus:u<s:=by dsimp [u];linarith
  have hsv:s<v:=by dsimp [v];linarith
  have hbnd (t:ℝ) (ht:t∈Icc u v):t∈Ioo r b ∧ d<deriv (deriv R) t:=by
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    obtain ⟨h₁,h₂⟩:=ht
    dsimp [u,v] at h₁ h₂
    constructor <;> linarith
  have hu:u∈Icc u v:=left_mem_Icc.mpr (hus.trans hsv).le
  have hv:v∈Icc u v:=right_mem_Icc.mpr (hus.trans hsv).le
  have hst:s∈Icc u v:=⟨hus.le,hsv.le⟩
  have hmon:StrictMonoOn (deriv R) (Icc u v):=strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (hD.continuousOn.mono (fun t ht=>(hbnd t ht).1))
    (fun t ht=>hd.trans (hbnd t (interior_subset ht)).2)
  exact ⟨s,u,v,d,(hbnd _ hu).1.1,hus,hsv,(hbnd _ hv).1.2,hd,hz,huniq,
    (hmon hu hst hus).trans_eq hz,hz ▸ hmon hst hv hsv,fun t ht=>(hbnd t ht).2.le⟩

end PlanarArxiv.AnnularGreen
