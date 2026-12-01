import PaperClosedGreenWeak
import PaperGreenInterior
import SignedGreenLinftyDirichlet

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff ENNReal
namespace PlanarArxiv.GreenOperator
open PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy
open RadialPower.ProjectedLinear RadialPower.ProjectionWeak RadialPower.SignedGreen
open RadialPower.SharpSchauder RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => PlanarPDE.Plane
variable (D : PlanarPDE.Domain)
local notation "μ" => volume.restrict D.region
local notation "r" => ENNReal.ofReal (((2:ℝ)+1)/2)
local instance boundedSourceMeasure : IsFiniteMeasure μ :=
  isFiniteMeasure_restrict.mpr (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
local instance boundedRowSourceExponent : Fact (1 ≤ r) := ⟨by norm_num⟩
variable (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)

/-- L2 source data suffice for the genuine H01 Green equation. The proof
identifies the actual potential with the variational solution by transposition. -/
theorem L2_source_green_isH01 (k : Lp ℝ r μ) {f : E → ℝ}
    (hk : k =ᵐ[μ] f) (hf2 : MemLp f 2 μ) :
    IsH01Poisson D.region f (potential D hg k) := by
  let U := potential D hg k
  have hUc := (continuous_zero_boundary D hg (by norm_num : (2:ℝ)≤2) k).1
  have hU2 := ClassicalH01.continuous_closed_memLp D hUc.continuousOn (2 : ENNReal)
  obtain ⟨w,hw,_⟩ := RadialPower.SignedGreen.l2_poisson_exists_unique D.isOpen
    (D.compact.isBounded.subset subset_closure) hf2
  have hw2 := hw.1.1.someWitness.memLp
  have he : (fun x => w x-U x) =ᵐ[μ] (0 : E → ℝ) := by
    change ∀ᵐ x ∂μ, w x-U x=0
    rw [ae_restrict_iff' D.isOpen.measurableSet]
    apply D.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · exact locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hw2.sub hU2).locallyIntegrable (by norm_num))
    · intro φ hφ hc hs
      have hφr := ClassicalH01.continuous_closed_memLp D hφ.continuous.continuousOn r
      let l := hφr.toLp φ
      have hl : l =ᵐ[μ] φ := hφr.coeFn_toLp
      let V := potential D hg l
      obtain ⟨hVc,hVz⟩ := continuous_zero_boundary D hg (by norm_num : (2:ℝ)≤2) l
      obtain ⟨hVi,hVΔ⟩ := potential_classical D hg (by norm_num : (2:ℝ)≤2) l hl
        (hφ.of_le (by norm_cast)).contDiffOn
      have hVw : IsH01Poisson D.region φ V := BoundaryRegularity.signed_C2_isH01Poisson
        D hg hVc.continuousOn hVz
        (fun x hx => (hVi x hx).contDiffAt (D.isOpen.mem_nhds hx))
        hφ.continuous.continuousOn hVΔ
      have ht := (isH01Poisson_reciprocity hw hVw).2.2
      have hrp := potential_transposition D hg k l
      have hlhs : (∫ x in D.region, U x*φ x) = ∫ x in D.region, f x*V x := by
        calc
          _ = ∫ x in D.region, U x*l x :=
            integral_congr_ae (hl.mono fun x hx => congrArg (fun z => U x*z) hx.symm)
          _ = _ := hrp
          _ = _ := integral_congr_ae (hk.mono fun x hx => congrArg (fun z => z*V x) hx)
      have hφ2 := ClassicalH01.continuous_closed_memLp D hφ.continuous.continuousOn (2 : ENNReal)
      have hout : ∀ x, x ∉ D.region → φ x • (w x-U x)=0 := by
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht)),zero_smul]
      rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hout]
      simp only [smul_eq_mul,mul_sub]
      have hiw : IntegrableOn (fun x => φ x*w x) D.region := hφ2.integrable_mul hw2
      have hiU : IntegrableOn (fun x => φ x*U x) D.region := hφ2.integrable_mul hU2
      rw [integral_sub hiw hiU]
      have hh : (∫ x in D.region, φ x*U x) = ∫ x in D.region, f x*V x := by
        simpa only [mul_comm] using hlhs
      rw [hh,←ht,sub_self]
  exact hw.congr_ae (he.mono fun x hx => sub_eq_zero.mp hx)


/-- The true potential of an essentially bounded measurable source is C1
in the interior. Bounded Newton potential plus the distributionally harmonic
remainder supplies the derivative, without derivatives of the source. -/
theorem bounded_source_interior_C1
    (f : Lp ℝ r μ) {a : E→ℝ}
    (he : f =ᵐ[μ] a) (hc : MemLp a ∞ μ) :
    ContDiffOn ℝ 1 (potential D hg f) D.region := by
  let Ω := D.region
  have ho := D.isOpen
  have hb := D.compact.isBounded.subset subset_closure
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨R,hR,hΩR⟩ := hb.subset_closedBall_lt 0 (0 : E)
  let M := (eLpNorm a ∞ μ).toReal
  have hM : 0≤M := ENNReal.toReal_nonneg
  have hMa : ∀ᵐ x ∂μ, |a x| ≤ M :=
    memLp_top_ae_abs_bound hc
  let g := Ω.indicator a
  have hgi : Integrable g := (integrable_indicator_iff ho.measurableSet).mpr
    (hc.integrable (by simp))
  have hgs : ∀ᵐ y ∂volume,y∉closedBall (0:E) R → g y=0 :=
    .of_forall (fun y hy=>indicator_of_notMem (fun h=>hy (hΩR h)) a)
  obtain ⟨_,_,hn⟩ := domain_bounded_newton_C1_holder ho hR hΩR
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
  obtain ⟨N,hN,hNe,_,_,_⟩ := hn a hc.1
    M hM hMa
  let U := potential D hg f
  have hUc : Continuous U := (continuous_zero_boundary D hg (by norm_num : (2:ℝ)≤2) f).1
  have hreg (x : E) (hx : x∈Ω) : HarmonicAt (U-N) x := by
    apply continuous_weak_harmonicAt ho (hUc.sub hN.continuous) _ hx
    intro φ hφ hφc hφs
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_cast : (2:ℕ∞ω)≤(∞:ℕ∞ω))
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
      ((Lp.memLp f).integrable (Fact.out : 1 ≤ r)) hφ2 hφc hφs
    simp_rw [mul_neg,integral_neg] at hUd
    have hsrc : (∫ y in Ω,φ y*f y) = ∫ y in Ω,a y*φ y :=
      integral_congr_ae (he.mono (fun y hy=>(congrArg (φ y*·) hy).trans (mul_comm _ _)))
    have hI (v : E→ℝ) (hv : Continuous v) :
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
