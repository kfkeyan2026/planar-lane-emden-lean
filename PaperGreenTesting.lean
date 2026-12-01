import PaperGreenOperator
import PDELibNextR25.Bubble.PlanarGreenDistribution

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Metric Filter
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear
open scoped Topology
namespace PlanarArxiv.GreenOperator
local notation "P" => EuclideanSpace ℝ (Fin 2)
private abbrev chart := complexPlaneIsometry

/-- A fixed pole has precisely one unit of distributional mass in physical
coordinates. The kernel representative used by the integral operator is
zero at the pole and outside the domain. -/
theorem test_fixed_pole (D : PlanarPDE.Domain)
    (hg : ∀ x∈frontier D.region, C2GraphBoundaryAt D.region x)
    {y : P} (hy : y∈D.region) {φ : P→ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D.region) :
    IntegrableOn (fun x=>K D hg (x,y)*(-Laplacian.laplacian φ x)) D.region ∧
    (∫ x in D.region, K D hg (x,y)*(-Laplacian.laplacian φ x))=φ y := by
  let A := Perron.domain D hg
  have hm : chart.symm y ∈ A.region := by
    change chart (chart.symm y) ∈ D.region
    rwa [chart.apply_symm_apply]
  have hs' : tsupport (φ ∘ chart) ⊆ A.region :=
    (tsupport_comp_subset_preimage φ chart.continuous).trans (preimage_mono hs)
  obtain ⟨hi,ht⟩ := PDELibNextR25.PlanarGreenRobin.kernel_test (φ:=φ ∘ chart) hm
    (hφ.comp chart.toContinuousLinearEquiv.contDiff) (hc.comp_homeomorph chart.toHomeomorph) hs'
  let F := fun x : P=>Perron.green D hg x y*(-Laplacian.laplacian φ x)
  have hcomp : (F ∘ chart) = (fun z=> PDELibNextR25.PlanarGreenRobin.kernel A (chart.symm y) z *
      (-Laplacian.laplacian (φ ∘ chart) z)) := by
    funext z
    simp only [F,Function.comp_apply,Perron.green,chart.symm_apply_apply,chart.laplacian_comp]
    rfl
  rw [←hcomp] at hi
  have hFi := (MeasureTheory.integrable_comp chart F).mp hi
  have hFt : (∫ x, F x)=φ y := by
    rw [←MeasureTheory.integral_comp chart F]
    change (∫ z, (F ∘ chart) z)=_
    rw [hcomp,ht]
    simp only [Function.comp_apply,chart.apply_symm_apply]
  have hzero (x : P) (hx : x∉D.region) : F x=0 := by
    have hl : Laplacian.laplacian φ x=0 := image_eq_zero_of_notMem_tsupport
      (fun h=>hx (hs (DifferentialGeometry.Analysis.tsupport_laplacian_subset φ h)))
    simp only [F,hl,neg_zero,mul_zero]
  have he : (fun x=>K D hg (x,y)*(-Laplacian.laplacian φ x)) =ᵐ[volume.restrict D.region] F := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet,(volume.restrict D.region).ae_ne y] with x hx hne
    have hw : (x,y)∈offDiagonal D := ⟨hx,hy,hne⟩
    simp only [K,indicator_of_mem hw,F]
  exact ⟨hFi.integrableOn.congr he.symm,(integral_congr_ae he).trans
    ((setIntegral_eq_integral_of_forall_compl_eq_zero hzero).trans hFt)⟩

end PlanarArxiv.GreenOperator
