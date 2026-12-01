import PaperRiemannPhysicalField
import PaperGraphNormalSign

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric Complex InnerProductSpace
open PlanarPDE.AllPathSourceRobin
open scoped Topology ContDiff RealInnerProductSpace
namespace PlanarArxiv.Conformal
private abbrev J := RadialPower.ProjectedLinear.complexPlaneIsometry
local notation "E" => PlanarPDE.Plane

/-- A bounded simply connected original C2 planar domain admits a genuine
closed-C1 holomorphic vector field with a uniform strictly outward component.
The map, its boundary derivative, and the disk contraction are all constructed
from the domain; no conformal map or outward flux is an additional premise. -/
theorem original_outward_holomorphic_field (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region,
      PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region x)
    (hsimple : IsSimplyConnected D.region) :
    ∃ (X : E → E) (c : ℝ), 0<c ∧ ContDiffOn ℝ 1 X (closure D.region) ∧
      (∀ x ∈ D.region, BoundaryFlux.ConformalDifferential (fderiv ℝ X x)) ∧
      ∀ A : BoundaryGaussChart D.region, ∀ s∈Ioo A.left A.right,
        c ≤ ⟪X (A.chart (s,0)),BoundaryFlux.graphUnitNormal A s⟫_ℝ := by
  obtain ⟨R⟩ := original_regular_riemann_map D hg hsimple
  obtain ⟨h,K,hK,hKD,hc,hz,heq,hneg⟩ := original_inverse_log_cutoff D hg R.toClosedRiemannMap
  let L := fderivWithin ℝ h (closure D.region)
  have hLc : ContinuousOn L (closure D.region) :=
    hc.continuousOn_fderivWithin (BoundaryGeometry.finite_C2_uniqueDiffOn_closure D.isOpen hg)
      (by norm_num)
  obtain ⟨M,hM⟩ := D.compact.exists_bound_of_continuousOn hLc
  let B : ℝ := |M|+1
  have hB : 0<B := by dsimp [B]; positivity
  have hLb (x : E) (hx : x ∈ closure D.region) : ‖L x‖≤B :=
    (hM x hx).trans (by dsimp [B]; linarith [le_abs_self M])
  let c : ℝ := 1/(2*B)
  have hcp : 0<c := by dsimp [c]; positivity
  obtain ⟨t,ht0,ht1,happrox⟩ := R.exists_boundaryField_uniform_approximation hcp
  let X := physicalRiemannField R t
  let X₁ := physicalRiemannField R 1
  have hreg := physicalRiemannField_regular D hg R ht0.le ht1
  refine ⟨X,c,hcp,hreg.1,hreg.2,?_⟩
  intro A s hs
  let x := A.chart (s,0)
  let n := BoundaryFlux.graphUnitNormal A s
  have hxf : x ∈ frontier D.region := A.bottom_mem_frontier (Ioo_subset_Icc_self hs)
  have hxn : x∉D.region := by
    intro hh
    exact hxf.2 (D.isOpen.interior_eq.symm ▸ hh)
  have hxK : x∉K := fun hh => hxn (hKD hh)
  have hdiff := hc.differentiableOn (by norm_num) x hxf.1
  have hnormal : L x = L x n • innerSL ℝ n :=
    BoundaryFlux.zero_trace_graph_normal A hs hdiff hz
  have hnonpos : ∀ᶠ y in 𝓝[D.region] x, h y≤0 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hxK)] with y hy hyK
    exact (hneg y hy hyK).le
  have hLn : 0≤L x n := BoundaryFlux.zero_trace_graph_normal_nonnegative A hs hdiff hz hnonpos
  have hLone : L x (X₁ x)=1 :=
    logarithmic_boundary_field_differential D hg R hxf (heq x hxK)
  have hnn : ‖n‖=1 := BoundaryFlux.graphUnitNormal_norm A s
  have hprod : 1=L x n*⟪X₁ x,n⟫_ℝ := by
    have hh := congrArg (fun Q : E →L[ℝ] ℝ => Q (X₁ x)) hnormal
    simpa only [hLone,smul_apply,smul_eq_mul,innerSL_apply_apply,
      real_inner_comm n (X₁ x)] using hh
  have hinner : 0<⟪X₁ x,n⟫_ℝ := by
    by_contra hh
    have hn0 : ⟪X₁ x,n⟫_ℝ≤0 := le_of_not_gt hh
    have hp := mul_nonpos_of_nonneg_of_nonpos hLn hn0
    linarith
  have hLnb : L x n≤B := calc
    L x n ≤ |L x n| := le_abs_self _
    _ ≤ ‖L x‖*‖n‖ := by simpa only [Real.norm_eq_abs] using (L x).le_opNorm n
    _ ≤ B := by rw [hnn,mul_one]; exact hLb x hxf.1
  have hlower : 1/B≤⟪X₁ x,n⟫_ℝ := by
    apply (div_le_iff₀ hB).mpr
    nlinarith [mul_le_mul_of_nonneg_right hLnb hinner.le]
  have hxcomplex : J.symm x ∈ closure (Perron.domain D hg).region := by
    change J.symm x ∈ closure (J.toHomeomorph ⁻¹' D.region)
    rw [←J.toHomeomorph.preimage_closure]
    change J (J.symm x) ∈ closure D.region
    simpa only [J.apply_symm_apply] using hxf.1
  have hnear : ‖X x-X₁ x‖<c := by
    change ‖J (R.boundaryField t (J.symm x))-J (R.boundaryField 1 (J.symm x))‖<c
    rw [←map_sub,J.norm_map]
    exact happrox _ hxcomplex
  have herr := (abs_real_inner_le_norm (X x-X₁ x) n).trans_lt (by simpa only [hnn,mul_one] using hnear)
  rw [inner_sub_left] at herr
  have hh := (abs_lt.mp herr).1
  change c≤⟪X x,n⟫_ℝ
  have hc2 : 2*c=1/B := by dsimp [c]; field_simp
  linarith

end PlanarArxiv.Conformal
