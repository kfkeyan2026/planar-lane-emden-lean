import TransportActualCoreBounds
import TransportUniformProfileMoving
import TransportAmplitudeChain
import Mathlib.Analysis.Calculus.Deriv.Shift

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter RadialShooting
open scoped Topology
namespace PlanarArxiv.Multicore
open RadialPower RadialPower.Matching RadialPower.ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Physical values of one finite-power cell at fixed centre and evaluation point. -/
def physicalCellPair (p κ:ℝ) (pf:∀s,PowerSolution p (κ*p) s) (ξ x:E) (ell s:ℝ):ℝ×ℝ :=
  let L:=p*concentrationRate κ+ell
  let r:=Real.exp L*‖x-ξ‖
  (amplitudeU p (κ*p) L/(κ*p)*(κ*p+(pf s).u r),
   amplitudeV p (κ*p) L/p*(p+(pf s).v r))

theorem uniform_cell_state_curve {k₀ k₁ m l u H R:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2 < m) (hH:0≤H):
    ∃P C:ℝ,1<P ∧ 0<C ∧ ∀p≥P,∀κ∈Icc k₀ k₁,∀pf:∀s,PowerSolution p (κ*p) s,
    ∀ξ x:E,‖x-ξ‖≤R → ∀ell s:ℝ→ℝ,∀τ DL DS:ℝ,
      |ell τ|≤H → s τ∈Icc l u → HasDerivAt ell DL τ → HasDerivAt s DS τ →
      |DL|+p^2*|DS|≤1 →
      ∃v:ℝ×ℝ,HasDerivAt (fun t=>physicalCellPair p κ pf ξ x (ell t) (s t)) v τ ∧ ‖v‖≤C/p:=by
  obtain ⟨P₀,C,hP₀,hC,hbound⟩:=uniform_actual_core_transport_bounds (R:=R)
    (M:=1) hJ hk₀ hk hm hH zero_le_one
  obtain ⟨P₁,_,hprof⟩:=hJ.uniform_moving_profile hk₀
  refine ⟨max P₀ P₁,C,hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro p hp κ hκ pf ξ x hx ell s τ DL DS hell hs hdell hds hspeed
  let L:=fun t=>p*concentrationRate κ+ell (τ+t)
  let r:=fun t=>Real.exp (L t)*‖x-ξ‖
  have hEll : HasDerivAt (fun t=>ell (τ+t)) DL 0 :=
    HasDerivAt.comp_const_add τ 0 (by simpa only [add_zero] using hdell)
  have hS : HasDerivAt (fun t=>s (τ+t)) DS 0 :=
    HasDerivAt.comp_const_add τ 0 (by simpa only [add_zero] using hds)
  have hL:HasDerivAt L DL 0:=hEll.const_add _
  have hr:HasDerivAt r (DL*r 0) 0:= (hL.exp.mul_const ‖x-ξ‖).congr_deriv (by dsimp [r];ring)
  have hd:=hprof p ((le_max_right _ _).trans hp) κ hκ (s τ) hs pf
    (fun t=>s (τ+t)) r DS (DL*r 0) (by simp) hS hr
    (.of_forall fun t=>mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  obtain ⟨hu,hv⟩:=physical_cell_amplitude_chain hL hd.fst hd.snd p (κ*p)
  let F:=fun t=>physicalCellPair p κ pf ξ x (ell t) (s t)
  have hpair:=hu.prodMk hv
  change HasDerivAt (fun t=>F (τ+t)) _ 0 at hpair
  have hτ:=HasDerivAt.comp_sub_const τ τ (by rw [sub_self];exact hpair)
  simp only [add_sub_cancel] at hτ
  refine ⟨_,hτ,?_⟩
  have hh:=(hbound p κ (s τ) (ell τ) ((le_max_left _ _).trans hp) hκ hs hell pf ξ x hx DL DS hspeed).2
  simp only [Prod.norm_def,Real.norm_eq_abs,L,r,add_zero]
  have hU:(pf (s (τ+0))).u=(pf (s τ)).u:=congrArg (fun t=>(pf (s t)).u) (add_zero τ)
  have hV:(pf (s (τ+0))).v=(pf (s τ)).v:=congrArg (fun t=>(pf (s t)).v) (add_zero τ)
  rw [hU,hV]
  apply max_le
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans hh
  · exact (le_add_of_nonneg_left (abs_nonneg _)).trans hh

end PlanarArxiv.Multicore
