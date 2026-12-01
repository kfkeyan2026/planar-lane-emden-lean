import LeastEnergyActualPositiveQuotient
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace
namespace PlanarPDE.AllPathSourceRobin
open RadialPower.ProjectionWeak RadialPower.ProjectedLinear
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
  RadialPower.Residual.Spatial RadialPower.Nondegenerate
  LeastEnergy.Actual GreenQuotient EnergyGrowth
local notation "E" => EuclideanSpace ℝ (Fin 2)
private theorem positive_pair_isH01Poisson {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {U V : E → ℝ}
    (hU2 : ContDiffOn ℝ 2 U Ω) (hV2 : ContDiffOn ℝ 2 V Ω)
    (hUc : ContinuousOn U (closure Ω)) (hVc : ContinuousOn V (closure Ω))
    (hU0 : EqOn U (fun _=>0) (frontier Ω)) (hV0 : EqOn V (fun _=>0) (frontier Ω))
    (hpos : ∀x∈Ω,0 < U x ∧ 0 < V x)
    (he : ∀x∈Ω,-Laplacian.laplacian U x=(V x)^p ∧
      -Laplacian.laplacian V x=(U x)^q) :
    IsH01Poisson Ω (fun x=>(V x)^p) U ∧
    IsH01Poisson Ω (fun x=>(U x)^q) V ∧
    ContDiffOn ℝ 1 U (closure Ω) ∧ ContDiffOn ℝ 1 V (closure Ω) := by
  have hFp : ContinuousOn (fun x=>(V x)^p) (closure Ω) :=
    hVc.rpow_const (fun _ _=>Or.inr (by linarith))
  have hFq : ContinuousOn (fun x=>(U x)^q) (closure Ω) :=
    hUc.rpow_const (fun _ _=>Or.inr (by linarith))
  have hFp1 : ContDiffOn ℝ 1 (fun x=>(V x)^p) Ω :=
    (hV2.of_le (by norm_num)).rpow_const_of_ne (fun x hx=>(hpos x hx).2.ne')
  have hFq1 : ContDiffOn ℝ 1 (fun x=>(U x)^q) Ω :=
    (hU2.of_le (by norm_num)).rpow_const_of_ne (fun x hx=>(hpos x hx).1.ne')
  have hPU := classical_C1_source_dirichlet_weak hΩ hb hg hU2 hUc hU0 hFp hFp1
    (fun x hx=>(he x hx).1)
  have hPV := classical_C1_source_dirichlet_weak hΩ hb hg hV2 hVc hV0 hFq hFq1
    (fun x hx=>(he x hx).2)
  exact ⟨hPU,hPV,(continuous_forcing_weak_solution_C1 hΩ hb hg hFp hPU hUc).1,
    (continuous_forcing_weak_solution_C1 hΩ hb hg hFq hPV hVc).1⟩

private theorem classical_gradient_ae {Ω : Set Plane} (hΩ : IsOpen Ω)
    {f : Plane → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (w : DeGiorgi.MemW1pWitness 2 f Ω) :
    w.weakGrad =ᵐ[volume.restrict Ω] DeGiorgi.smoothGradField f := by
  have hh := ae_all_iff.mpr (weakGrad_ae_eq_classicalPartial hΩ hf w)
  filter_upwards [hh] with x hx
  ext i
  exact hx i

/-- Both equations are tested against the opposite actual H01 component.
The integrable cross density is the literal classical gradient product. -/
theorem positive_exponent_energy_identity (D : Domain)
    (hg : ∀ x ∈ frontier D.region,C4GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (s : Solution D p q) :
    IntegrableOn (fun x => (s.v x)^(p+1)) D.region ∧
    IntegrableOn (fun x => (s.u x)^(q+1)) D.region ∧
    IntegrableOn (fun x => ⟪DeGiorgi.smoothGradField s.u x,
      DeGiorgi.smoothGradField s.v x⟫_ℝ) D.region ∧
    (∫ x in D.region,⟪DeGiorgi.smoothGradField s.u x,DeGiorgi.smoothGradField s.v x⟫_ℝ) =
      ∫ x in D.region,(s.v x)^(p+1) ∧
    (∫ x in D.region,(s.v x)^(p+1)) = ∫ x in D.region,(s.u x)^(q+1) := by
  have hb := D.compact.isBounded.subset subset_closure
  have hu : ContDiffOn ℝ 2 s.u D.region := fun x hx => (s.smooth_u x hx).contDiffWithinAt
  have hv : ContDiffOn ℝ 2 s.v D.region := fun x hx => (s.smooth_v x hx).contDiffWithinAt
  have hP := positive_pair_isH01Poisson D.isOpen hb hg hp hq
    hu hv s.continuous_u s.continuous_v s.boundary_u s.boundary_v
    (fun x hx => ⟨s.positive_u x hx,s.positive_v x hx⟩)
    (fun x hx => ⟨s.equation_u x hx,s.equation_v x hx⟩)
  have hPu := hP.1
  have hPv := hP.2.1
  let wu := DeGiorgi.MemW1p.someWitness hPu.1.1
  let wv := DeGiorgi.MemW1p.someWitness hPv.1.1
  have eu := hPu.2 wu _ hPv.1 wv
  have ev := hPv.2 wv _ hPu.1 wu
  have hgu := classical_gradient_ae D.isOpen (hu.of_le (by norm_num)) wu
  have hgv := classical_gradient_ae D.isOpen (hv.of_le (by norm_num)) wv
  have hgrad : (fun x => ⟪wu.weakGrad x,wv.weakGrad x⟫_ℝ) =ᵐ[volume.restrict D.region]
      (fun x => ⟪DeGiorgi.smoothGradField s.u x,DeGiorgi.smoothGradField s.v x⟫_ℝ) := by
    filter_upwards [hgu,hgv] with x hx hy
    rw [hx,hy]
  have hVpow : (fun x => (s.v x)^p*s.v x) =ᵐ[volume.restrict D.region]
      (fun x => (s.v x)^(p+1)) := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact (Real.rpow_add_one' (s.positive_v x hx).le (by linarith : p+1 ≠ 0)).symm
  have hUpow : (fun x => (s.u x)^q*s.u x) =ᵐ[volume.restrict D.region]
      (fun x => (s.u x)^(q+1)) := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact (Real.rpow_add_one' (s.positive_u x hx).le (by linarith : q+1 ≠ 0)).symm
  have hgweak : Integrable (fun x => ⟪wu.weakGrad x,wv.weakGrad x⟫_ℝ) (volume.restrict D.region) :=
    (wu.weakGrad_memLp.norm.integrable_mul wv.weakGrad_memLp.norm).mono'
      (wu.weakGrad_memLp.1.inner wv.weakGrad_memLp.1)
      (Eventually.of_forall fun x => norm_inner_le_norm _ _)
  have eqV : (∫ x in D.region,⟪DeGiorgi.smoothGradField s.u x,DeGiorgi.smoothGradField s.v x⟫_ℝ) =
      ∫ x in D.region,(s.v x)^(p+1) :=
    (integral_congr_ae hgrad).symm.trans (eu.2.trans (integral_congr_ae hVpow))
  have esym : (∫ x in D.region,⟪wu.weakGrad x,wv.weakGrad x⟫_ℝ) =
      ∫ x in D.region,⟪wv.weakGrad x,wu.weakGrad x⟫_ℝ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => real_inner_comm _ _
  have eqU : (∫ x in D.region,(s.v x)^(p+1)) = ∫ x in D.region,(s.u x)^(q+1) :=
    (integral_congr_ae hVpow).symm.trans (eu.2.symm.trans
      (esym.trans (ev.2.trans (integral_congr_ae hUpow))))
  exact ⟨eu.1.congr hVpow,ev.1.congr hUpow,hgweak.congr hgrad,eqV,eqU⟩

/-- Genuine cross-gradient energy positivity for every positive exponent,
including the finite initial segment below the asymptotic threshold. -/
theorem actual_positive_exponent_energy_pos (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 0<p) (hq : 0<q) (Z : Solution D p q) :
    0<solutionEnergy Z := by
  obtain ⟨_,_,_,hE,_⟩ := positive_exponent_energy_identity D hg hp hq Z
  change 0<∫x in D.region,⟪DeGiorgi.smoothGradField Z.u x,DeGiorgi.smoothGradField Z.v x⟫_ℝ
  rw [hE]
  exact positive_domain_power_integral D (by linarith) Z.continuous_v Z.positive_v
end PlanarPDE.AllPathSourceRobin
