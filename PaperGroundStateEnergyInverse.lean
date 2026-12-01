import PaperGroundStateEnergyPoisson

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace DeGiorgi ContinuousLinearMap
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateEnergy
open RadialPower.ProjectionWeak
local notation "E" => AmbientSpace 2

theorem valueMap_gradient {Ω:Set E} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (g:Energy hΩ) (hw:MemW1pWitness 2 (valueMap (by norm_num) hΩ hb g) Ω) :
    gradLpOfWitness hw=(g:Lp E 2 (volume.restrict Ω)) := by
  obtain ⟨hw0,_,he⟩:=valueMap_spec (by norm_num) hΩ hb g
  calc
    gradLpOfWitness hw=gradLpOfWitness hw0 :=
      MemLp.toLp_congr hw.weakGrad_memLp hw0.weakGrad_memLp (MemW1pWitness.ae_eq hΩ hw hw0)
    _=_:=he

/-- The Green inverse is the genuine product of the value map and its
Hilbert adjoint. Its output satisfies the H01 Poisson equation against
every H01 test and every weak-gradient representative. -/
theorem valueMap_adjoint_poisson {Ω:Set E} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (f:Lp ℝ 2 (volume.restrict Ω)) :
    IsH01Poisson Ω f
      (valueMap (by norm_num) hΩ hb ((valueMap (by norm_num) hΩ hb).adjoint f)) := by
  let j:=valueMap (by norm_num) hΩ hb
  let g:Energy hΩ:=j.adjoint f
  obtain ⟨_,hg0,_⟩:=valueMap_spec (by norm_num) hΩ hb g
  refine ⟨hg0,?_⟩
  intro hw φ hφ hφw
  obtain ⟨k,hk,hjk⟩:=h01_energy_representation (by norm_num) hΩ hb hφ hφw
  refine ⟨(Lp.memLp f).integrable_mul hφw.memLp,?_⟩
  calc
    (∫x in Ω,inner ℝ (hw.weakGrad x) (hφw.weakGrad x))=inner ℝ g k :=
      (energy_inner_eq hΩ hw hφw g k (valueMap_gradient hΩ hb g hw).symm hk).symm
    _=inner ℝ f (j k) := adjoint_inner_left j k f
    _=inner ℝ f (hφw.memLp.toLp φ) := by rw[hjk]
    _=∫x in Ω,f x*φ x := by
      rw[L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hφw.memLp.coeFn_toLp] with x hx
      simp only[hx,real_inner_comm]
      rfl

/-- Any genuine weak solution agrees almost everywhere with `j j* f`;
this pins the operator to the physical Dirichlet problem. -/
theorem poisson_eq_valueMap_adjoint {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (f:Lp ℝ 2 (volume.restrict Ω))
    {u:E→ℝ} (hu:IsH01Poisson Ω f u) :
    u=ᵐ[volume.restrict Ω]
      valueMap (by norm_num) hΩ hb ((valueMap (by norm_num) hΩ hb).adjoint f) :=
  hu.ae_unique hΩ hb (valueMap_adjoint_poisson hΩ hb f)

end PlanarArxiv.GroundStateEnergy
