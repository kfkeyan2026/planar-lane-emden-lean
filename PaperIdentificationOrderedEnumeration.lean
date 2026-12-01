import PaperFiniteCoresData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
namespace PlanarArxiv.Multicore
open PlanarPDE
local notation "Plane" => PlanarPDE.Plane

theorem ordered_energy_atom_enumeration (D:Domain) (F:Finset (closure D.region))
    {N:ℕ} (a:Fin N→Plane) (hinj:Function.Injective a) (hinside:∀i,a i∈D.region)
    (himage:F.image Subtype.val=Finset.univ.image a) :
    N=F.card ∧ ∃e:Fin N≃{b // b∈F},∀i,(e i).val.val=a i := by
  classical
  have hm (i:Fin N):(⟨a i,subset_closure (hinside i)⟩:closure D.region)∈F:=by
    have hi:a i∈F.image Subtype.val:=himage.symm ▸ Finset.mem_image_of_mem a (Finset.mem_univ i)
    obtain ⟨b,hb,he⟩:=Finset.mem_image.mp hi
    have he':b=⟨a i,subset_closure (hinside i)⟩:=Subtype.ext he
    simpa only [he'] using hb
  let f:=fun i=>(⟨⟨a i,subset_closure (hinside i)⟩,hm i⟩:{b // b∈F})
  have hf:Function.Bijective f:=by
    constructor
    · intro i j he
      exact hinj (congrArg (fun z:{b // b∈F}=>z.val.val) he)
    · intro b
      have hb:(b.val:Plane)∈Finset.univ.image a:=himage ▸ Finset.mem_image_of_mem Subtype.val b.property
      obtain ⟨i,_hi,he⟩:=Finset.mem_image.mp hb
      exact ⟨i,Subtype.ext (Subtype.ext he)⟩
  let e:=Equiv.ofBijective f hf
  have hc:N=F.card:=by
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_congr e
  exact ⟨hc,e,fun _=>rfl⟩

end PlanarArxiv.Multicore
