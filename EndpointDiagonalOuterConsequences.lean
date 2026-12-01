import EndpointDiagonalConsequences
import ConstructionGreenCompactBounds
import ConstructionFiniteCoefficientJets

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators
namespace RadialPower.ReducedEquations
open Matching ProjectedLinear MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Fixed limiting fields on the whole closed exterior, including the true
within derivatives at the original boundary. -/
def EndpointFixedOuterAccuracy {Ω:Set E} {N:ℕ} {p κ:ℝ}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (D:EndpointPositiveDatum Ω N p κ) (ξstar:Fin N→E) (a b r ε:ℝ) : Prop :=
  let eU:=fun x:E=>endpointExponent p κ*D.U x-
    8*Real.pi*a*(∑i,canonicalGreen hΩ hb hg (x,ξstar i))
  let eV:=fun x:E=>endpointExponent p κ*D.V x-
    8*Real.pi*b*(∑i,canonicalGreen hΩ hb hg (x,ξstar i))
  ∀x∈closure Ω,(∀i,r≤‖x-ξstar i‖)→
    ContDiffWithinAt ℝ 1 eU (closure Ω) x ∧ ContDiffWithinAt ℝ 1 eV (closure Ω) x ∧
    ∀j:ℕ,j≤1→‖iteratedFDerivWithin ℝ j eU (closure Ω) x‖+
      ‖iteratedFDerivWithin ℝ j eV (closure Ω) x‖<ε

namespace EndpointDiagonalSupply
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
  {hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x} {ξstar:Fin N→E}
  {κ lowerP lowerQ:ℕ→ℝ}
  (F:EndpointDiagonalSupply hΩ hb hg ξstar κ lowerP lowerQ)

/-- The reference coefficients may converge to any constants. The fixed
Green field and its C1 bounds are supplied by the actual Green kernel. -/
theorem outer_reference_limit (hstar:∀i,ξstar i∈Ω) {a b:ℝ}
    (ha:Tendsto (fun n=>Real.exp (1/(1+κ n))) atTop (𝓝 a))
    (hb':Tendsto (fun n=>Real.exp (κ n/(1+κ n))) atTop (𝓝 b)) :
    ∀r>0,∀ε>0,∀ᶠn in atTop,EndpointFixedOuterAccuracy hΩ hb hg (F.data n) ξstar a b r ε := by
  intro r hr ε hε
  have hT:IsCompact (range ξstar):=(finite_range ξstar).isCompact
  have hTΩ:range ξstar⊆Ω:=by rintro x ⟨i,rfl⟩; exact hstar i
  obtain ⟨B,_hB,hgreen⟩:=(canonicalGreen_closed_compact_jets hΩ hb hg hT hTΩ hr).1
  let du:=fun n=>8*Real.pi*(Real.exp (1/(1+κ n))-a)
  let dv:=fun n=>8*Real.pi*(Real.exp (κ n/(1+κ n))-b)
  let err:=fun n=>(N:ℝ)*B*(|du n|+|dv n|)
  have hdu:Tendsto du atTop (𝓝 0):=by
    simpa only [du,sub_self,mul_zero] using (ha.sub_const a).const_mul (8*Real.pi)
  have hdv:Tendsto dv atTop (𝓝 0):=by
    simpa only [dv,sub_self,mul_zero] using (hb'.sub_const b).const_mul (8*Real.pi)
  have herr:Tendsto err atTop (𝓝 0):=by
    simpa only [err,abs_zero,add_zero,mul_zero] using
      (hdu.abs.add hdv.abs).const_mul ((N:ℝ)*B)
  filter_upwards [F.outer_limit r hr (ε/2) (by positivity),
    herr.eventually (gt_mem_nhds (show 0<ε/2 by positivity))] with n hn hnerr
  let eU:=fun x:E=>endpointExponent (F.p n) (κ n)*(F.data n).U x-
    8*Real.pi*a*(∑i,canonicalGreen hΩ hb hg (x,ξstar i))
  let eV:=fun x:E=>endpointExponent (F.p n) (κ n)*(F.data n).V x-
    8*Real.pi*b*(∑i,canonicalGreen hΩ hb hg (x,ξstar i))
  change ∀x∈closure Ω,(∀i,r≤‖x-ξstar i‖)→
    ContDiffWithinAt ℝ 1 eU (closure Ω) x ∧ ContDiffWithinAt ℝ 1 eV (closure Ω) x ∧
    ∀j:ℕ,j≤1→‖iteratedFDerivWithin ℝ j eU (closure Ω) x‖+
      ‖iteratedFDerivWithin ℝ j eV (closure Ω) x‖<ε
  intro x hx hfar
  let G:=fun i (y:E)=>canonicalGreen hΩ hb hg (y,ξstar i)
  let f:=fun y:E=>endpointExponent (F.p n) (κ n)*(F.data n).U y-
    8*Real.pi*Real.exp (1/(1+κ n))*(∑i,G i y)
  let g:=fun y:E=>endpointExponent (F.p n) (κ n)*(F.data n).V y-
    8*Real.pi*Real.exp (κ n/(1+κ n))*(∑i,G i y)
  let u:=fun y:E=>∑i,du n*G i y
  let v:=fun y:E=>∑i,dv n*G i y
  have hh:=hn x hx hfar
  change ContDiffWithinAt ℝ 1 f (closure Ω) x ∧ ContDiffWithinAt ℝ 1 g (closure Ω) x ∧
    (∀j:ℕ,j≤1→‖iteratedFDerivWithin ℝ j f (closure Ω) x‖+
      ‖iteratedFDerivWithin ℝ j g (closure Ω) x‖<ε/2) at hh
  have hG i:=hgreen (ξstar i) (mem_range_self i) x hx (hfar i)
  have huniq:=finite_C4_uniqueDiffOn_closure hΩ hb hg
  have hu:=finite_coefficient_within_jet_bound huniq hx (fun _:Fin N=>du n) G
    (fun i=>(hG i).1) (fun i j hj=>(hG i).2 j hj)
  have hv:=finite_coefficient_within_jet_bound huniq hx (fun _:Fin N=>dv n) G
    (fun i=>(hG i).1) (fun i j hj=>(hG i).2 j hj)
  have heU:eU=fun y=>f y+u y:=by
    funext y
    simp only [eU,f,u,du,G,←Finset.mul_sum]
    ring
  have heV:eV=fun y=>g y+v y:=by
    funext y
    simp only [eV,g,v,dv,G,←Finset.mul_sum]
    ring
  rw [heU,heV]
  refine ⟨hh.1.add hu.1,hh.2.1.add hv.1,?_⟩
  intro j hj
  have hj':(j:ℕ∞ω)≤1:=by exact_mod_cast hj
  rw [fun_iteratedFDerivWithin_add_apply (hh.1.of_le hj') (hu.1.of_le hj') huniq hx,
    fun_iteratedFDerivWithin_add_apply (hh.2.1.of_le hj') (hv.1.of_le hj') huniq hx]
  have hbnd:‖iteratedFDerivWithin ℝ j u (closure Ω) x‖+
      ‖iteratedFDerivWithin ℝ j v (closure Ω) x‖≤err n:=by
    apply (add_le_add (hu.2 j hj) (hv.2 j hj)).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,err]
    ring
  have h1:=norm_add_le (iteratedFDerivWithin ℝ j f (closure Ω) x)
    (iteratedFDerivWithin ℝ j u (closure Ω) x)
  have h2:=norm_add_le (iteratedFDerivWithin ℝ j g (closure Ω) x)
    (iteratedFDerivWithin ℝ j v (closure Ω) x)
  have h3:=hh.2.2 j hj
  linarith

theorem outer_ratio_atTop (hstar:∀i,ξstar i∈Ω) (hκ:Tendsto κ atTop atTop) :
    ∀r>0,∀ε>0,∀ᶠn in atTop,
      EndpointFixedOuterAccuracy hΩ hb hg (F.data n) ξstar 1 (Real.exp 1) r ε := by
  have h:=EndpointExhaustion.reference_amplitudes_ratio_atTop hκ
  exact F.outer_reference_limit hstar h.1 h.2

theorem outer_ratio_zero (hstar:∀i,ξstar i∈Ω) (hκ:Tendsto κ atTop (𝓝 0)) :
    ∀r>0,∀ε>0,∀ᶠn in atTop,
      EndpointFixedOuterAccuracy hΩ hb hg (F.data n) ξstar (Real.exp 1) 1 r ε := by
  have h:=EndpointExhaustion.reference_amplitudes_ratio_zero hκ
  exact F.outer_reference_limit hstar h.1 h.2

end EndpointDiagonalSupply
end RadialPower.ReducedEquations
