import PaperIdentificationExponentialAlgebra
import Mathlib.Data.Finset.Card

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Filter
open scoped Topology BigOperators
namespace PlanarArxiv.Multicore

theorem sum_erase_enumeration {ι:Type*} [DecidableEq ι] (F:Finset ι)
    (e:Fin F.card≃{a // a∈F}) (i:Fin F.card) (f:ι→ℝ) :
    (∑j∈Finset.univ.erase i,f (e j))=∑a∈F.erase (e i),f a := by
  apply Finset.sum_bij (fun j _=>(e j).val)
  · intro j hj
    refine Finset.mem_erase.mpr ⟨?_,(e j).property⟩
    intro he
    exact (Finset.mem_erase.mp hj).1 (e.injective (Subtype.ext he))
  · intro j hj k hk he
    exact e.injective (Subtype.ext he)
  · intro a ha
    let j:=e.symm ⟨a,(Finset.mem_erase.mp ha).2⟩
    have he:(e j).val=a:=congrArg Subtype.val (e.apply_symm_apply ⟨a,(Finset.mem_erase.mp ha).2⟩)
    refine ⟨j,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,he⟩
    intro hji
    exact (Finset.mem_erase.mp ha).1 (by rw [←he,hji])
  · intro j hj
    rfl

theorem ExpSmall.finite_uniform {ι:Type*} (F:Finset ι) {p:ℕ→ℝ}
    (hp:Tendsto p atTop atTop) (f:ι→ℕ→ℝ) (hf:∀i∈F,ExpSmall p (f i)) :
    ∃c>0,∃C>0,∀ᶠn in atTop,∀i∈F,|f i n|≤C*Real.exp (-c*p n) := by
  classical
  have hsum:=ExpSmall.finset_sum F hp (fun i n=>|f i n|) (fun i hi=>(hf i hi).abs)
  obtain ⟨c,hc,C,hC,hbound⟩:=hsum
  refine ⟨c,hc,C,hC,?_⟩
  filter_upwards [hbound] with n hn i hi
  have hnonneg:0≤∑j∈F,|f j n|:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  rw [abs_of_nonneg hnonneg] at hn
  exact (Finset.single_le_sum (fun j _=>abs_nonneg (f j n)) hi).trans hn

end PlanarArxiv.Multicore
