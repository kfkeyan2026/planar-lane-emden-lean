import ReducedHarmonicJointJets
import ReducedBCFJointC1
import TransportCompactBCFLocalC1
import NonlinearClosedBackground

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff BoundedContinuousFunction
namespace RadialPower.ReducedC1
open NonlinearFixedPoint TransportCorrection LinearInverse ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The harmonic difference between an actual Poisson family and its
entire cells supplies Hessian continuity from uniform value continuity.
Together with the actual closed-gradient C1 map this gives joint C1. -/
theorem harmonic_offset_gradient_joint_contDiffOn
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {U : Set X} (hU : IsOpen U) {Ω:Set E} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (f c:X→E→ℝ)
    (hfc2:∀t∈U,ContDiffOn ℝ 2 (f t) (closure Ω))
    (hc2:∀t,ContDiff ℝ 2 (c t))
    (hc:ContDiffOn ℝ 1 (fun z:X×E=>c z.1 z.2) (U×ˢ univ))
    (hcg:ContDiffOn ℝ 1 (fun z:X×E=>fderiv ℝ (c z.1) z.2) (U×ˢ univ))
    (B:X→closure Ω →ᵇ ℝ) (hB:ContinuousOn B U)
    (heB:∀t∈U,∀x:closure Ω,B t x=f t x)
    (J:X→closure Ω →ᵇ (E→L[ℝ]ℝ)) (hJ:ContDiffOn ℝ 1 J U)
    (heJ:∀t∈U,∀x:E,∀hx:x∈Ω,J t ⟨x,subset_closure hx⟩=fderiv ℝ (f t) x)
    (hh:∀t∈U,HarmonicOnNhd (fun x=>f t x-c t x) Ω) :
    ContDiffOn ℝ 1 (fun z:X×E=>fderiv ℝ (f z.1) z.2) (U×ˢ Ω) := by
  let :CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  let C:X→closure Ω →ᵇ ℝ:=fun t=>closedContinuousDatum hb (c t) (hc2 t).continuous.continuousOn
  have hC:ContinuousOn C U:=by
    intro t ht
    exact (compact_fiber_bcf_contDiffAt hb.isCompact_closure hU _ hc C
      (fun _ _=>rfl) ht).continuousAt.continuousWithinAt
  let L: C(closure Ω,ℝ) ≃L[ℝ] (closure Ω →ᵇ ℝ):=
    (ContinuousMap.linearIsometryBoundedOfCompact (closure Ω) ℝ ℝ).toContinuousLinearEquiv
  let H:X→C(closure Ω,ℝ):=fun t=>L.symm (B t-C t)
  have hH:ContinuousOn H U:=L.symm.continuous.comp_continuousOn (hB.sub hC)
  have heH:∀t∈U,∀x:closure Ω,(fun y=>f t y-c t y) x=H t x:=by
    intro t ht x
    change f t x-c t x=B t x-C t x
    rw [heB t ht]
    rfl
  have hHess:=harmonic_family_hessian_joint_continuousOn hU hΩ H hH
    (fun t x=>f t x-c t x) heH hh
  have hcgH:ContinuousOn (fun z:X×E=>fderiv ℝ (fderiv ℝ (c z.1)) z.2) (U×ˢ Ω):=by
    have ht:ContinuousOn (fun z:X×E=>(fderiv ℝ (fun q:X×E=>fderiv ℝ (c q.1) q.2) z).comp
        (ContinuousLinearMap.inr ℝ X E)) (U×ˢ univ):=
      (hcg.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) (by norm_num)).clm_comp continuousOn_const
    apply (ht.mono (fun _ h=>⟨h.1,mem_univ _⟩)).congr
    intro z hz
    have hd:=((hcg.contDiffAt ((hU.prod isOpen_univ).mem_nhds
      ⟨hz.1,mem_univ _⟩)).differentiableAt (by norm_num)).hasFDerivAt
    have hl:HasFDerivAt (fun y:E=>(z.1,y)) (ContinuousLinearMap.inr ℝ X E) z.2:=by
      simpa only [ContinuousLinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add] using
        ((ContinuousLinearMap.inr ℝ X E).hasFDerivAt (x:=z.2)).const_add (z.1,(0:E))
    exact (hd.comp z.2 hl).fderiv
  have hfH:ContinuousOn (fun z:X×E=>fderiv ℝ (fderiv ℝ (f z.1)) z.2) (U×ˢ Ω):=by
    apply (hHess.add hcgH).congr
    intro z hz
    have hfat:∀y∈Ω,ContDiffAt ℝ 2 (f z.1) y:=fun y hy=>
      ((hfc2 z.1 hz.1 y (subset_closure hy)).contDiffAt
        (mem_of_superset (hΩ.mem_nhds hy) subset_closure))
    have he : (fun y=>fderiv ℝ (fun x=>f z.1 x-c z.1 x) y) =ᶠ[𝓝 z.2]
        (fun y=>fderiv ℝ (f z.1) y-fderiv ℝ (c z.1) y):=by
      filter_upwards [hΩ.mem_nhds hz.2] with y hy
      exact fderiv_sub ((hfat y hy).differentiableAt (by norm_num))
        ((hc2 z.1).differentiable (by norm_num) y)
    change fderiv ℝ (fderiv ℝ (f z.1)) z.2 =
      fderiv ℝ (fderiv ℝ (fun x=>f z.1 x-c z.1 x)) z.2+fderiv ℝ (fderiv ℝ (c z.1)) z.2
    rw [he.fderiv_eq]
    have hfD:=((hfat z.2 hz.2).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
    have hcD:DifferentiableAt ℝ (fderiv ℝ (c z.1)) z.2:=((hc2 z.1).contDiffAt.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
    rw [fderiv_fun_sub hfD hcD,sub_add_cancel]
  apply bcf_family_joint_contDiffOn_one hU hΩ subset_closure J hJ _
    (fun t ht x hx=>(heJ t ht x hx).symm) _ hfH
  intro z hz
  have ha:ContDiffAt ℝ 2 (f z.1) z.2:=
    (hfc2 z.1 hz.1 z.2 (subset_closure hz.2)).contDiffAt
      (mem_of_superset (hΩ.mem_nhds hz.2) subset_closure)
  exact ((ha.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt

end RadialPower.ReducedC1




