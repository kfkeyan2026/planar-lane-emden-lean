import PaperGreenCompact
import LinearWeakHarmonicPointwise
import SharpLocalizedOddContinuity
import DifferentialGeometry.Analysis.Integration.Integral.Laplacian

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set MeasureTheory Metric Filter InnerProductSpace PlanarPDE PlanarPDE.NormalizedBoundary
open RadialPower.ProjectedLinear DifferentialGeometry.Analysis
open scoped Topology ContDiff
namespace PlanarArxiv.GreenOperator
local notation "P" => EuclideanSpace ℝ (Fin 2)
variable (D : PlanarPDE.Domain) (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)
local notation "μ" => volume.restrict D.region
variable {p : ℝ} (hp : 2≤p)
local notation "r" => ENNReal.ofReal ((p+1)/p)

include hp in
/-- Identification of the integral Green inverse with an arbitrary classical
Dirichlet solution. Regularity is needed only inside the domain. -/
theorem classical_representation [Fact (1 ≤ r)] (f : Lp ℝ r μ) {w : P → ℝ}
    (hw : ContinuousOn w (closure D.region)) (hz : EqOn w (fun _=>0) (frontier D.region))
    (hs : ∀ x∈D.region, ContDiffAt ℝ 2 w x)
    (hP : ∀ᵐ x ∂μ, -Laplacian.laplacian w x = f x) :
    EqOn w (potential D hg f) (closure D.region) := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  let v := D.region.indicator w
  have hvc : Continuous v := RadialPower.SharpSchauder.continuous_zero_indicator hw hz
  have hvw {x : P} (hx : x ∈ D.region) : v =ᶠ[nhds x] w := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    exact indicator_of_mem hy w
  have hvcl {x : P} (hx : x ∈ closure D.region) : v x = w x := by
    by_cases hi : x∈D.region
    · exact (hvw hi).eq_of_nhds
    · have hb : x∈frontier D.region := ⟨hx,by simpa only [D.isOpen.interior_eq] using hi⟩
      exact (indicator_of_notMem hi w).trans (hz hb).symm
  let U := potential D hg f
  obtain ⟨hUc,hUz⟩ := continuous_zero_boundary D hg hp f
  let H := v - U
  have hH : Continuous H := hvc.sub hUc
  have hHbd (x : P) (hx : x ∈ frontier D.region) : H x = 0 := by
    change v x - U x = 0
    rw [hvcl (frontier_subset_closure hx),hz hx]
    simp only [U,hUz hx,sub_zero]
  have hHarm (x : P) (hx : x∈D.region) : HarmonicAt H x := by
    apply continuous_weak_harmonicAt D.isOpen hH _ hx
    intro φ hφ hc hsub
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_cast : (2:ℕ∞ω)≤∞)
    have hLc : Continuous (Laplacian.laplacian φ) := continuous_iff_continuousAt.mpr
      (fun _=>hφ2.contDiffAt.continuousAt_laplacian)
    have htest := distribution D hg (Lp.stronglyMeasurable f).measurable
      ((Lp.memLp f).integrable (Fact.out : 1 ≤ r)) hφ2 hc hsub
    simp_rw [mul_neg,integral_neg] at htest
    have hparts := integral_smul_laplacian_eq_integral_laplacian_smul («μ» := volume)
      hφ2 hc (fun y hy=>(hs y (hsub hy)).congr_of_eventuallyEq (hvw (hsub hy)))
    have hleft : (∫ y in D.region,φ y*Laplacian.laplacian v y) =
        ∫ y,φ y*Laplacian.laplacian v y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [image_eq_zero_of_notMem_tsupport (fun ht=>hy (hsub ht)),zero_mul]
    have hright : (∫ y in D.region,v y*Laplacian.laplacian φ y) =
        ∫ y,v y*Laplacian.laplacian φ y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [image_eq_zero_of_notMem_tsupport (fun ht=>hy (hsub (tsupport_laplacian_subset φ ht))),mul_zero]
    have he : (∫ y in D.region, φ y*Laplacian.laplacian v y) = -(∫ y in D.region,φ y*f y) := by
      rw [←integral_neg]
      apply integral_congr_ae
      filter_upwards [hP,ae_restrict_mem D.isOpen.measurableSet] with y hy hyΩ
      rw [←hy,(laplacian_congr_nhds (hvw hyΩ)).eq_of_nhds,mul_neg,neg_neg]
    have hvint : (∫ y in D.region,v y*Laplacian.laplacian φ y) = -(∫ y in D.region,φ y*f y) := by
      rw [hright,←he,hleft]
      simpa only [smul_eq_mul,mul_comm (Laplacian.laplacian φ _)] using hparts.symm
    have hI (g : P→ℝ) (hgc : Continuous g) :
        IntegrableOn (fun y=>g y*Laplacian.laplacian φ y) D.region :=
      ((hgc.mul hLc).continuousOn.integrableOn_compact D.compact).mono_set subset_closure
    change (∫ y in D.region,(v y-U y)*Laplacian.laplacian φ y) = 0
    simp_rw [sub_mul]
    rw [integral_sub (hI v hvc) (hI U hUc),hvint]
    dsimp only [U]
    linarith only [htest]
  have hu := le_of_laplacian_nonneg_of_le_frontier D.compact hH.continuousOn.upperSemicontinuousOn
    (fun x hx=>(hHarm x (interior_subset hx)).1)
    (fun x hx=>(hHarm x (interior_subset hx)).2.eq_of_nhds.ge)
    (fun x hx=>(hHbd x hx).le)
  have hl := le_of_laplacian_nonneg_of_le_frontier (C:=0) D.compact hH.neg.continuousOn.upperSemicontinuousOn
    (fun x hx=>(hHarm x (interior_subset hx)).1.neg)
    (fun x hx=>by
      have he : Laplacian.laplacian H x = 0 := (hHarm x (interior_subset hx)).2.eq_of_nhds
      rw [laplacian_neg]; change 0 ≤ -Laplacian.laplacian H x; rw [he,neg_zero])
    (fun x hx=>by change -H x ≤ 0; rw [hHbd x hx,neg_zero])
  intro x hx
  have h0 : H x = 0 := le_antisymm (hu x hx) (neg_nonpos.mp (hl x hx))
  exact (hvcl hx).symm.trans (sub_eq_zero.mp h0)

end PlanarArxiv.GreenOperator
