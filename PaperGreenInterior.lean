import PaperGreenCompact
import PaperClassicalPotential
import LinearWeakHarmonicPointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace PlanarPDE PlanarPDE.NormalizedBoundary
open RadialPower.SignedGreen RadialPower.SharpSchauder RadialPower.ProjectionWeak
  RadialPower.ProjectedLinear RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open scoped Topology ContDiff
namespace PlanarArxiv.GreenOperator
local notation "P" => EuclideanSpace ℝ (Fin 2)
variable (D : PlanarPDE.Domain) (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)
local notation "μ" => volume.restrict D.region
variable {p : ℝ} (hp : 2≤p)

include hp in
/-- A source continuous up to the boundary gives a Green potential that is
C¹ in the interior. Only the bounded-source Newton estimates enter here. -/
theorem interior_C1 [Fact (1 ≤ ENNReal.ofReal ((p+1)/p))]
    (f : Lp ℝ (ENNReal.ofReal ((p+1)/p)) μ) {a : P→ℝ}
    (he : f =ᵐ[μ] a) (hc : ContinuousOn a (closure D.region)) :
    ContDiffOn ℝ 1 (potential D hg f) D.region := by
  let Ω := D.region
  have ho := D.isOpen
  have hb := D.compact.isBounded.subset subset_closure
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨R,hR,hΩR⟩ := hb.subset_closedBall_lt 0 (0 : P)
  obtain ⟨B,hB⟩ := D.compact.exists_bound_of_continuousOn hc
  let M := max B 0
  have hM : 0≤M := le_max_right _ _
  have hMa : ∀ᵐ x ∂μ, |a x| ≤ M :=
    (ae_restrict_mem ho.measurableSet).mono (fun x hx=>(hB x (subset_closure hx)).trans (le_max_left _ _))
  let g := Ω.indicator a
  have hgi : Integrable g := (integrable_indicator_iff ho.measurableSet).mpr
    ((hc.integrableOn_compact D.compact).mono_set subset_closure)
  have hgs : ∀ᵐ y ∂volume,y∉closedBall (0:P) R → g y=0 :=
    .of_forall (fun y hy=>indicator_of_notMem (fun h=>hy (hΩR h)) a)
  obtain ⟨_,_,hn⟩ := domain_bounded_newton_C1_holder ho hR hΩR
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
  obtain ⟨N,hN,hNe,_,_,_⟩ := hn a ((hc.mono subset_closure).aestronglyMeasurable ho.measurableSet)
    M hM hMa
  let U := potential D hg f
  have hUc : Continuous U := (continuous_zero_boundary D hg hp f).1
  have hreg (x : P) (hx : x∈Ω) : HarmonicAt (U-N) x := by
    apply continuous_weak_harmonicAt ho (hUc.sub hN.continuous) _ hx
    intro φ hφ hφc hφs
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_cast : (2:ℕ∞ω)≤∞)
    have hlc : Continuous (Laplacian.laplacian φ) :=
      continuous_iff_continuousAt.mpr (fun _=>hφ2.contDiffAt.continuousAt_laplacian)
    have hNt := (newton_extension_laplacian_test hR hgi hgs hN hNe hφ2 hφc (hφs.trans hΩR)).2.2
    have hNd : (∫ y in Ω,N y*Laplacian.laplacian φ y) = -(∫ y in Ω,a y*φ y) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy=>by
        rw [image_eq_zero_of_notMem_tsupport (fun ht=>hy (hφs
          (DifferentialGeometry.Analysis.tsupport_laplacian_subset φ ht))),mul_zero]),hNt]
      congr 1
      rw [←integral_indicator ho.measurableSet]
      apply integral_congr_ae
      exact .of_forall (fun y=>by by_cases hy:y∈D.region <;> simp [g,Ω,hy])
    have hUd := distribution D hg (Lp.stronglyMeasurable f).measurable
      ((Lp.memLp f).integrable (Fact.out : 1 ≤ ENNReal.ofReal ((p+1)/p))) hφ2 hφc hφs
    simp_rw [mul_neg,integral_neg] at hUd
    have hsrc : (∫ y in Ω,φ y*f y) = ∫ y in Ω,a y*φ y :=
      integral_congr_ae (he.mono (fun y hy=>(congrArg (φ y*·) hy).trans (mul_comm _ _)))
    have hI (v : P→ℝ) (hv : Continuous v) :
        IntegrableOn (fun y=>v y*Laplacian.laplacian φ y) Ω :=
      ((hv.mul hlc).continuousOn.integrableOn_compact D.compact).mono_set subset_closure
    change (∫ y in Ω,(U y-N y)*Laplacian.laplacian φ y)=0
    simp_rw [sub_mul]
    rw [integral_sub (hI U hUc) (hI N hN.continuous),hNd]
    change - (∫ y in Ω,U y*Laplacian.laplacian φ y) = ∫ y in Ω,φ y*f y at hUd
    linarith only [hUd,hsrc]
  intro x hx
  have h := ((hreg x hx).1.of_le (by norm_num : (1:ℕ∞ω)≤2)).add hN.contDiffAt
  simpa only [Pi.sub_apply,sub_add_cancel] using h.contDiffWithinAt (s:=Ω)

end PlanarArxiv.GreenOperator
