import PaperRiemannHolomorphicField
import PaperConformalStress

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric Complex InnerProductSpace
open scoped Topology ContDiff
namespace PlanarArxiv.Conformal
private abbrev J := RadialPower.ProjectedLinear.complexPlaneIsometry
local notation "E" => PlanarPDE.Plane

def physicalRiemannField {Ω : Set ℂ} (R : RegularRiemannMap Ω) (s : ℝ) (x : E) : E :=
  J (R.boundaryField s (J.symm x))

theorem physical_holomorphic_conformal {f : ℂ → ℂ} {x : E}
    (hf : DifferentiableAt ℂ f (J.symm x)) :
    BoundaryFlux.ConformalDifferential
      (fderiv ℝ (fun y => J (f (J.symm y))) x) := by
  have hd := J.toContinuousLinearEquiv.hasFDerivAt.comp x
    (hf.hasDerivAt.complexToReal_fderiv.comp x J.symm.toContinuousLinearEquiv.hasFDerivAt)
  change HasFDerivAt (fun y => J (f (J.symm y))) _ x at hd
  rw [hd.fderiv]
  constructor <;> simp [J,
    RadialPower.ProjectedLinear.complexPlaneIsometry,
    Complex.orthonormalBasisOneI_repr_apply,Complex.orthonormalBasisOneI_repr_symm_apply,
    EuclideanSpace.single]

theorem physicalRiemannField_regular (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region,
      PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region x)
    (R : RegularRiemannMap (Perron.domain D hg).region)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ContDiffOn ℝ 1 (physicalRiemannField R s) (closure D.region) ∧
      ∀ x ∈ D.region,
        BoundaryFlux.ConformalDifferential (fderiv ℝ (physicalRiemannField R s) x) := by
  have hmap : MapsTo J.symm (closure D.region) (closure (Perron.domain D hg).region) := by
    intro x hx
    change J.symm x ∈ closure (J.toHomeomorph ⁻¹' D.region)
    rw [←J.toHomeomorph.preimage_closure]
    change J (J.symm x) ∈ closure D.region
    simpa only [J.apply_symm_apply] using hx
  refine ⟨J.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    ((R.boundaryField_closed_C1 hs0 hs1).comp J.symm.toContinuousLinearEquiv.contDiff.contDiffOn hmap),?_⟩
  intro x hx
  have hm : J.symm x ∈ (Perron.domain D hg).region := by
    change J (J.symm x) ∈ D.region
    simpa only [J.apply_symm_apply] using hx
  exact physical_holomorphic_conformal
    ((R.boundaryField_holomorphic hs0 hs1 _ hm).differentiableAt
      ((Perron.domain D hg).isOpen.mem_nhds hm))

/-- At a genuine boundary point the logarithmic-modulus differential sends
the limiting conformal field to exactly one. This fixes its outward sign. -/
theorem logarithmic_boundary_field_differential (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region,
      PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region x)
    (R : RegularRiemannMap (Perron.domain D hg).region)
    {h : E → ℝ} {x : E} (hx : x ∈ frontier D.region)
    (he : h =ᶠ[𝓝 x] (fun y => Real.log ‖R.inverse (J.symm y)‖)) :
    fderivWithin ℝ h (closure D.region) x (physicalRiemannField R 1 x)=1 := by
  let z := J.symm x
  have hz : z ∈ frontier (Perron.domain D hg).region := by
    change J.symm x ∈ frontier (J.toHomeomorph ⁻¹' D.region)
    rw [←J.toHomeomorph.preimage_frontier]
    change J (J.symm x) ∈ frontier D.region
    simpa only [J.apply_symm_apply] using hx
  have hmap : MapsTo J.symm (closure D.region) (closure (Perron.domain D hg).region) := by
    intro y hy
    change J.symm y ∈ closure (J.toHomeomorph ⁻¹' D.region)
    rw [←J.toHomeomorph.preimage_closure]
    change J (J.symm y) ∈ closure D.region
    simpa only [J.apply_symm_apply] using hy
  have hnorm : ‖R.inverse z‖=1 := R.toClosedRiemannMap.inverse_norm_boundary hz
  have hn : R.inverse z≠0 := by intro hh; norm_num [hh] at hnorm
  have hfinv := (R.inverse_hasFDeriv z hz.1).comp x
    J.symm.toContinuousLinearEquiv.hasFDerivAt.hasFDerivWithinAt hmap
  have hlog := (DifferentialGeometry.Analysis.hasFDerivAt_log_norm_complex hn).comp_hasFDerivWithinAt x hfinv
  change HasFDerivWithinAt (fun y => Real.log ‖R.inverse (J.symm y)‖) _ (closure D.region) x at hlog
  have hh := hlog.congr_of_eventuallyEq (he.filter_mono nhdsWithin_le_nhds) he.self_of_nhds
  rw [hh.fderivWithin (BoundaryGeometry.finite_C2_uniqueDiffOn_closure D.isOpen hg x hx.1)]
  simp only [physicalRiemannField,RegularRiemannMap.boundaryField,one_smul,
    ContinuousLinearMap.comp_apply,smul_apply,one_apply_eq_self,smul_eq_mul,innerSL_apply_apply]
  change (‖R.inverse z‖^2)⁻¹ * inner ℝ (R.inverse z)
    (R.inverseDerivative z * J.symm (J (R.inverse z * R.derivative (R.inverse z)))) = 1
  rw [J.symm_apply_apply]
  rw [R.derivative_inverse_eq z hz.1]
  have hmul : R.inverseDerivative z * (R.inverse z * (R.inverseDerivative z)⁻¹)=R.inverse z := by
    field_simp [R.inverseDerivative_ne_zero z hz.1]
  rw [hmul,real_inner_self_eq_norm_sq,hnorm]
  norm_num

end PlanarArxiv.Conformal
