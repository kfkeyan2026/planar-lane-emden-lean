import PaperIdentificationUniformExpSum
import PaperIdentificationGreenSourceAlgebra

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

theorem green_potential_zero_outside (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (f:Plane→ℝ) {x:Plane} (hx:x∉D.region) : GreenOperator.potential D hg f x=0:=by
  change (∫z in D.region,GreenOperator.K D hg (x,z)*f z)=0
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall (fun z=>by
    have hn:(x,z)∉GreenOperator.offDiagonal D:=fun hz=>hx hz.1
    simp only [GreenOperator.K,indicator_of_notMem hn,zero_mul,Pi.zero_apply])

theorem sum_point_enumeration {ι:Type*} [DecidableEq ι] (F:Finset ι)
    (e:Fin F.card≃{a // a∈F}) (f:ι→ℝ) : (∑i,f (e i))=∑a∈F,f a := by
  classical
  apply Finset.sum_bij (fun i _=>(e i).val)
  · intro i _
    exact (e i).property
  · intro i _ j _ he
    exact e.injective (Subtype.ext he)
  · intro a ha
    refine ⟨e.symm ⟨a,ha⟩,Finset.mem_univ _,?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨a,ha⟩)
  · intro i _
    rfl

theorem sum_finset_subtype {ι:Type*} (F:Finset ι) [Fintype {a // a∈F}]
    (f:ι→ℝ) : (∑i:{a // a∈F},f i)=∑a∈F,f a :=
  (Finset.sum_subtype F (fun _=>Iff.rfl) f).symm

end PlanarArxiv.Multicore
