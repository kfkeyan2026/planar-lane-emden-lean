import TubeUniquenessClassicalPoisson
import NonlinearClassicalHessianLp
import PlanarPDE

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace
namespace PlanarPDE.EnergyGrowth
open RadialPower.ProjectionWeak RadialPower.ProjectedLinear
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
  RadialPower.Residual.Spatial

private theorem classical_gradient_ae {Ω : Set Plane} (hΩ : IsOpen Ω)
    {f : Plane → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (w : DeGiorgi.MemW1pWitness 2 f Ω) :
    w.weakGrad =ᵐ[volume.restrict Ω] DeGiorgi.smoothGradField f := by
  have hh := ae_all_iff.mpr (weakGrad_ae_eq_classicalPartial hΩ hf w)
  filter_upwards [hh] with x hx
  ext i
  exact hx i

/-- Both equations are tested against the opposite actual H01 component.
The integrable cross density is the literal classical gradient product. -/
theorem classical_solution_energy_identity (D : Domain)
    (hg : ∀ x ∈ frontier D.region,C4GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (s : Solution D p q) :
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
  have hP := RadialPower.TubeUniqueness.classical_positive_pair_isH01Poisson D.isOpen hb hg hp hq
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

end PlanarPDE.EnergyGrowth
