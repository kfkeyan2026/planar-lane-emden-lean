import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set

namespace RadialPower.ReducedEquations

/-- On compact parameter and center spaces, a jointly continuous reduced
map with exactly one zero in each fiber has a continuous selected zero.
This applies directly to a compact kappa interval and a fixed compact
configuration neighborhood. -/
theorem continuous_unique_zero_selection {T X Y:Type*}
    [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [Zero Y]
    (F:T×X→Y) (hF:Continuous F) (hunique:∀t,∃!x,F (t,x)=0) :
    ∃z:T→X,Continuous z ∧ (∀t,F (t,z t)=0) ∧
      (∀t x,F (t,x)=0→x=z t) := by
  classical
  let Z := {w:T×X // F w=0}
  have hclosed:IsClosed {w:T×X | F w=0}:=isClosed_eq hF continuous_const
  let :CompactSpace Z:=isCompact_iff_compactSpace.mp hclosed.isCompact
  have hinj:Function.Injective (fun w:Z=>w.val.1) := by
    intro a b hab
    apply Subtype.ext
    apply Prod.ext hab
    obtain ⟨x,hx,hxunique⟩:=hunique a.val.1
    have ha:a.val.2=x:=hxunique a.val.2 a.property
    have hb:b.val.2=x:=hxunique b.val.2 (by simpa only [hab] using b.property)
    exact ha.trans hb.symm
  have hsurj:Function.Surjective (fun w:Z=>w.val.1) := by
    intro t
    obtain ⟨x,hx,_⟩:=hunique t
    exact ⟨⟨(t,x),hx⟩,rfl⟩
  let e:Z≃T:=Equiv.ofBijective (fun w:Z=>w.val.1) ⟨hinj,hsurj⟩
  have he:Continuous e:=continuous_fst.comp continuous_subtype_val
  have hei:Continuous e.symm:=he.continuous_symm_of_equiv_compact_to_t2
  let z:T→X:=fun t=>(e.symm t).val.2
  have hz:Continuous z:=continuous_snd.comp (continuous_subtype_val.comp hei)
  have hzero (t:T):F (t,z t)=0 := by
    have ht:(e.symm t).val.1=t:=e.apply_symm_apply t
    have hh:F ((e.symm t).val.1,(e.symm t).val.2)=0:=(e.symm t).property
    simpa only [z,ht] using hh
  refine ⟨z,hz,hzero,?_⟩
  intro t x hx
  obtain ⟨y,_hy,huniq⟩:=hunique t
  exact (huniq x hx).trans (huniq (z t) (hzero t)).symm

/-- The actual solution family remains continuous after substituting a
continuous center selection. No implicit differentiability in kappa is
required. -/
theorem continuous_solution_along_selected_centers {T X Y:Type*}
    [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Y]
    (S:T×X→Y) (z:T→X) (hS:Continuous S) (hz:Continuous z) :
    Continuous (fun t=>S (t,z t)) := hS.comp (continuous_id.prodMk hz)

end RadialPower.ReducedEquations
