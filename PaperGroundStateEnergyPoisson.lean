import PaperGroundStateEnergy
import ProjectionWeakVariationalPoisson

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace DeGiorgi
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateEnergy
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

def valueMap {Ω:Set E} (hd:2≤d) (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω) :
    Energy hΩ→L[ℝ]Lp ℝ 2 (volume.restrict Ω) :=
  (exists_value_map hd hΩ hb).choose

theorem valueMap_smooth {Ω:Set E} (hd:2≤d) (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    {u:E→ℝ} (hu:IsSmoothTestOn Ω u) :
    valueMap hd hΩ hb ⟨smoothGradToLp hΩ hu,
      (smoothGradSubmodule hΩ).le_topologicalClosure ⟨u,hu,rfl⟩⟩=smoothFunToLp hΩ hu :=
  (exists_value_map hd hΩ hb).choose_spec.1 u hu

theorem valueMap_spec {Ω:Set E} (hd:2≤d) (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (g:Energy hΩ) : ∃ hw:MemW1pWitness 2 (valueMap hd hΩ hb g) Ω,
      MemH01 (valueMap hd hΩ hb g) Ω ∧ gradLpOfWitness hw=(g:Lp E 2 (volume.restrict Ω)) :=
  (exists_value_map hd hΩ hb).choose_spec.2 g

/-- Every genuine H01 function belongs to the gradient completion and its
value under the Poincaré extension is exactly its L² class. -/
theorem h01_energy_representation {Ω:Set E} (hd:2≤d) (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) {u:E→ℝ} (hu:MemH01 u Ω)
    (hw:MemW1pWitness 2 u Ω) :
    ∃g:Energy hΩ, (g:Lp E 2 (volume.restrict Ω))=gradLpOfWitness hw ∧
      valueMap hd hΩ hb g=hw.memLp.toLp u := by
  let μ:=volume.restrict Ω
  obtain ⟨hu_mem,hw0,φ,hφ_smooth,hφ_cpt,hφ_sub,hφ_fun,hφ_grad⟩:=hu
  have hgrad_ae : hw0.weakGrad=ᵐ[μ]hw.weakGrad := MemW1pWitness.ae_eq hΩ hw0 hw
  have hgradLp_eq : gradLpOfWitness hw0=gradLpOfWitness hw :=
    MemLp.toLp_congr hw0.weakGrad_memLp hw.weakGrad_memLp hgrad_ae
  let hφtest : ∀n,IsSmoothTestOn Ω (φ n):=fun n=>⟨hφ_smooth n,hφ_cpt n,hφ_sub n⟩
  let hφw : ∀n,MemW1pWitness 2 (φ n) Ω:=fun n=>smoothTestWitness hΩ (hφtest n)
  have hfun : Tendsto (fun n=>smoothFunToLp hΩ (hφtest n)) atTop (𝓝 (hw.memLp.toLp u)) := by
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (f:=φ)
      (f_ℒp:=fun n=>(hφw n).memLp) (f_lim:=u) (f_lim_ℒp:=hw.memLp)).2 hφ_fun
  have hv : Tendsto (fun n=>eLpNorm (fun x=>(hφw n).weakGrad x-hw0.weakGrad x) 2 μ)
      atTop (𝓝 0) := by
    exact tendsto_eLpNorm_vector_of_componentwise
      (fun n i=>by
        exact MemLp.ae_eq (Eventually.of_forall fun _=>rfl)
          (((hφw n).weakGrad_component_memLp i).sub (hw0.weakGrad_component_memLp i)))
      (fun i=>by
        refine Tendsto.congr' (Eventually.of_forall fun n=>?_) (hφ_grad i)
        apply eLpNorm_congr_ae
        exact Eventually.of_forall fun x=>by
          simp only[hφw,smoothTestWitness,smoothGradField,PiLp.toLp_apply])
  have ht : Tendsto (fun n=>smoothGradToLp hΩ (hφtest n)) atTop (𝓝 (gradLpOfWitness hw)) := by
    rw[←hgradLp_eq]
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (f:=fun n=>(hφw n).weakGrad)
      (f_ℒp:=fun n=>(hφw n).weakGrad_memLp)
      (f_lim:=hw0.weakGrad) (f_lim_ℒp:=hw0.weakGrad_memLp)).2 hv
  have hg : gradLpOfWitness hw∈Energy hΩ := by
    apply (smoothGradSubmodule hΩ).isClosed_topologicalClosure.mem_of_tendsto ht
    exact Eventually.of_forall fun n=>(smoothGradSubmodule hΩ).le_topologicalClosure
      ⟨φ n,hφtest n,rfl⟩
  let g:Energy hΩ:=⟨gradLpOfWitness hw,hg⟩
  let gs:ℕ→Energy hΩ:=fun n=>⟨smoothGradToLp hΩ (hφtest n),
    (smoothGradSubmodule hΩ).le_topologicalClosure ⟨φ n,hφtest n,rfl⟩⟩
  have hgs : Tendsto gs atTop (𝓝 g):=tendsto_subtype_rng.mpr ht
  refine ⟨g,rfl,?_⟩
  apply tendsto_nhds_unique ((valueMap hd hΩ hb).continuous.tendsto g |>.comp hgs)
  convert hfun using 1
  funext n
  exact valueMap_smooth hd hΩ hb (hφtest n)

/-- The inherited Hilbert inner product is the integral of the actual
weak gradients, independently of the chosen witnesses. -/
theorem energy_inner_eq {Ω:Set E} (hΩ:IsOpen Ω)
    {u v:E→ℝ} (hu:MemW1pWitness 2 u Ω) (hv:MemW1pWitness 2 v Ω)
    (g k:Energy hΩ)
    (hg:(g:Lp E 2 (volume.restrict Ω))=gradLpOfWitness hu)
    (hk:(k:Lp E 2 (volume.restrict Ω))=gradLpOfWitness hv) :
    inner ℝ g k=∫x in Ω,inner ℝ (hu.weakGrad x) (hv.weakGrad x) := by
  change inner ℝ (g:Lp E 2 (volume.restrict Ω)) (k:Lp E 2 (volume.restrict Ω))=_
  rw[hg,hk,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.weakGrad_memLp.coeFn_toLp,hv.weakGrad_memLp.coeFn_toLp] with x hx hy
  rw[show (gradLpOfWitness hu) x=hu.weakGrad x from hx,
    show (gradLpOfWitness hv) x=hv.weakGrad x from hy]

end PlanarArxiv.GroundStateEnergy
