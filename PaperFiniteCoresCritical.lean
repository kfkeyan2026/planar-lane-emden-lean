import PaperFiniteCoresBalance
import ReducedInteractionAlgebra
import ReducedGradientNorm
import PaperPerronDiagonal

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.ReducedEquations
local notation "Plane" => PlanarPDE.Plane

/-- The paper's actual Robin interaction energy, built from the Perron
kernel on the original domain. -/
def actualInteractionEnergy (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) {N:ℕ} (a:Fin N→Plane) : ℝ :=
  interactionEnergy (Perron.robinValue D hg) (Perron.green D hg) a

theorem actual_interaction_coordinate_gradient (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {N:ℕ} (a:Fin N→Plane) (ha:∀i,a i∈D.region) (hinj:Function.Injective a) (i:Fin N) :
    DeGiorgi.smoothGradField (fun x=>actualInteractionEnergy D hg (Function.update a i x)) (a i) =
      DeGiorgi.smoothGradField (Perron.robinValue D hg) (a i) -
      (2:ℝ) • ∑j∈Finset.univ.erase i,DeGiorgi.smoothGradField (fun x=>Perron.green D hg x (a j)) (a i) := by
  classical
  let S := fun x=>∑j∈Finset.univ.erase i,Perron.green D hg x (a j)
  let C := ∑j∈Finset.univ.erase i,
    (RadialPower.Matching.configurationPhi (Perron.robinValue D hg) (Perron.green D hg) a j+
      Perron.green D hg (a j) (a i))
  have hR : DifferentiableAt ℝ (Perron.robinValue D hg) (a i) :=
    ((Perron.robinValue_C2 D hg).contDiffAt (D.isOpen.mem_nhds (ha i))).differentiableAt (by norm_num)
  have hG : ∀j∈Finset.univ.erase i,DifferentiableAt ℝ (fun x=>Perron.green D hg x (a j)) (a i) := by
    intro j hj
    exact (Perron.green_harmonic_field D hg (ha i) (ha j)
      (fun he=>(Finset.mem_erase.mp hj).1 (hinj he).symm)).1.differentiableAt (by norm_num)
  have hS : DifferentiableAt ℝ S (a i) := DifferentiableAt.fun_sum hG
  have he : (fun x=>actualInteractionEnergy D hg (Function.update a i x)) =ᶠ[𝓝 (a i)]
      (fun x=>Perron.robinValue D hg x-2*S x+C) := by
    filter_upwards [D.isOpen.mem_nhds (ha i)] with x hx
    unfold actualInteractionEnergy
    rw [interactionEnergy_update]
    have hs : (∑j∈Finset.univ.erase i,Perron.green D hg (a j) x)=S x := by
      apply Finset.sum_congr rfl
      intro j _
      exact Perron.green_symmetric D hg (ha j) hx
    rw [hs]
    dsimp [S,C]
    ring
  simp only [smoothGradField_eq_gradient,gradient]
  rw [he.fderiv_eq,fderiv_add_const]
  erw [fderiv_sub hR (hS.const_mul 2),fderiv_const_mul hS]
  dsimp [S]
  rw [fderiv_fun_sum hG,map_sub,map_smul,map_sum]

/-- Enumerating a finite core set retains the exact off-diagonal sum. -/
theorem finite_core_enumeration_sum {X:Type*} [DecidableEq X] (F:Finset X)
    {Y:Type*} [AddCommMonoid Y] (f:X→Y) (i:Fin F.card) :
    (∑j∈Finset.univ.erase i,f (F.equivFin.symm j)) =
      ∑b∈F.erase (F.equivFin.symm i).val,f b := by
  classical
  apply Finset.sum_bij (fun j _=>(F.equivFin.symm j).val)
  · intro j hj
    refine Finset.mem_erase.mpr ⟨?_,(F.equivFin.symm j).property⟩
    intro he
    exact (Finset.mem_erase.mp hj).1 (F.equivFin.symm.injective (Subtype.ext he))
  · intro j _ k _ he
    exact F.equivFin.symm.injective (Subtype.ext he)
  · intro b hb
    let j := F.equivFin ⟨b,Finset.mem_of_mem_erase hb⟩
    refine ⟨j,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,?_⟩
    · intro he
      have hh := congrArg (fun l:Fin F.card=>(F.equivFin.symm l).val) he
      have hbne := (Finset.mem_erase.mp hb).1
      apply hbne
      simpa only [j,Equiv.symm_apply_apply] using hh
    · exact congrArg Subtype.val (F.equivFin.symm_apply_apply _)
  · intro j _
    rfl

/-- The unweighted Robin equations are exactly vanishing of the true
coordinate gradients of the manuscript interaction energy. -/
theorem finite_core_critical_configuration (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (F:Finset (closure D.region)) (hF:∀a∈F,(a:Plane)∈D.region)
    (hb:∀a∈F,DeGiorgi.smoothGradField (Perron.robinValue D hg) a =
      (2:ℝ) • ∑b∈F.erase a,DeGiorgi.smoothGradField (fun x=>Perron.green D hg x b) a) :
    ∃a:Fin F.card→Plane,Function.Injective a ∧ (∀i,a i∈D.region) ∧
      (∀x:closure D.region,x∈F↔∃i,a i=x) ∧
      ∀i,DeGiorgi.smoothGradField (fun x=>actualInteractionEnergy D hg (Function.update a i x)) (a i)=0 := by
  classical
  let a : Fin F.card→Plane := fun i=>(F.equivFin.symm i).val
  have hinj : Function.Injective a := by
    intro i j he
    exact F.equivFin.symm.injective (Subtype.ext (Subtype.ext he))
  have ha : ∀i,a i∈D.region := fun i=>hF _ (F.equivFin.symm i).property
  refine ⟨a,hinj,ha,?_,?_⟩
  · intro x
    constructor
    · intro hx
      exact ⟨F.equivFin ⟨x,hx⟩,congrArg (fun z:F=>(z.val:Plane)) (F.equivFin.symm_apply_apply _)⟩
    · rintro ⟨i,hi⟩
      have he : (F.equivFin.symm i).val=x := Subtype.ext hi
      exact he ▸ (F.equivFin.symm i).property
  · intro i
    rw [actual_interaction_coordinate_gradient D hg a ha hinj i]
    have hh := hb _ (F.equivFin.symm i).property
    rw [hh]
    have he := finite_core_enumeration_sum F
      (fun b=>DeGiorgi.smoothGradField (fun x=>Perron.green D hg x b) (a i)) i
    change (2:ℝ) • _-(2:ℝ) • _=0
    rw [he,sub_self]

end PlanarArxiv.Multicore
