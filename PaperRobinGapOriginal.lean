import PaperRobinGapPairedData
import PaperRobinGapGroundExtraction
import PaperRobinGapQuantizedTransfer
import ConstructionParameterSelection

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology BigOperators
namespace PlanarArxiv.RobinGap
open PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy.Actual Concentration Multicore
open RadialPower RadialPower.Matching RadialPower.ReducedEquations PlanarArxiv.Construction
local notation "Plane" => PlanarPDE.Plane

/-- The sharp identity at every concentrating subsequence, with the same
exponents in the least-energy reference and any ordering of the atoms. -/
theorem sharp_on_atoms_original {D:Domain}
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn:IsPreconnected D.region)
    {p q:ℕ→ℝ} (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (Z:∀n,Solution D (p n) (q n)) {k₀ k₁:ℝ} (hk₀:0<k₀) (hr:∀n,q n/p n∈Icc k₀ k₁):
    SharpOnAtoms hg Z:=by
  apply sharp_on_atoms_of_quantized_subsequences hg hconn hpt hqt Z hk₀ hr
  intro j hj hp hq κ _hκI hκ hp₀ hq₀ Q k a ha hi hen
  have hk:k₀≤k₁:=(hr 0).1.trans (hr 0).2
  obtain ⟨m,l,u,_,_,hJ,hm,_⟩:=construction_parameter_selection hk₀ hk
  obtain ⟨v,hv,hp2,hq2,W,_hleast,hM,G,ζ,hG,hζ,hmin,Q',_,hQ⟩:=
    simultaneous_ground_extraction hg hconn Q (hpt.comp hj.tendsto_atTop) (hqt.comp hj.tendsto_atTop)
      hk₀ (fun n=>hr (j n)) id strictMono_id
  have hpt':=hpt.comp (hj.comp hv).tendsto_atTop
  have hqt':=hqt.comp (hj.comp hv).tendsto_atTop
  have hr' n:=hr (j (v n))
  have hκ':=hκ.comp hv.tendsto_atTop
  have hp' n:=hp (v n)
  have hq' n:=hq (v n)
  have hen':∀z:closure D.region,z∈Q'.atoms.points ↔ ∃i,a i=z:=by simpa only [hQ] using hen
  obtain ⟨X⟩:=physical_cell_data_of_quantized hconn Q' hp' hq' hpt' hqt' hk₀ hr' hκ'
    hJ hm a ha hi hen'
  let b:Fin 1→Plane:=fun _=>ζ
  have hζen (z:closure D.region):z∈G.atoms.points ↔ ∃i,b i=z:=by
    rw [hG,Finset.mem_singleton]
    exact ⟨fun h=>⟨0,congrArg Subtype.val h.symm⟩,fun ⟨_,h⟩=>Subtype.ext h.symm⟩
  obtain ⟨Y⟩:=physical_cell_data_of_quantized hconn G hp' hq' hpt' hqt' hk₀ hr' hκ'
    hJ hm b (fun _ _ _=>Subsingleton.elim _ _) (fun _=>hζ) hζen
  have hMlim:Tendsto (fun n=>P (p (j (v n))) (q (j (v n)))*solutionEnergy (W n)) atTop (𝓝 atomMass):=by
    simpa only [atomMass,hG,Finset.card_singleton,Nat.cast_one,mul_one,one_mul,Function.comp_apply,id_eq] using G.energy_limit
  have hag:a∈admissibleConfigurations k D.region:=⟨hi,fun _ _ h=>ha.ne h⟩
  have hgap:=physical_gap_of_paired_data hJ hk₀ hm hp' hq' hpt' hqt' hr' hκ' hag hζ hmin.csInf_eq.symm X Y hMlim
  refine ⟨v,hv,?_⟩
  apply hgap.congr'
  filter_upwards with n
  change (P (p (j (v n))) (q (j (v n))))^2*(solutionEnergy (Z (j (v n)))-(k:ℝ)*solutionEnergy (W n))=_
  rw [←hM n]
  rfl

end PlanarArxiv.RobinGap