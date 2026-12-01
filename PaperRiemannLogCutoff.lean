import PaperRiemannC2Closed
import PaperCompactLaplacianC1
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Metric Complex Function InnerProductSpace
open scoped Topology ContDiff
namespace PlanarArxiv.Conformal
private abbrev J := RadialPower.ProjectedLinear.complexPlaneIsometry
local notation "E" => PlanarPDE.Plane

namespace ClosedRiemannMap
variable {Ω : Set ℂ} (R : ClosedRiemannMap Ω)

include R in
theorem isOpen_region : IsOpen Ω := by simpa only [R.target_eq] using R.e.open_target

theorem inverse_analyticAt {x : ℂ} (hx : x ∈ Ω) : AnalyticAt ℂ R.inverse x := by
  apply (R.inverse_holomorphic.analyticAt (R.isOpen_region.mem_nhds hx)).congr
  filter_upwards [R.isOpen_region.mem_nhds hx] with y hy
  exact R.inverse_eq hy

theorem inverse_mem_disk {x : ℂ} (hx : x ∈ Ω) : R.inverse x ∈ ball 0 1 := by
  rw [←R.inverse_eq hx]
  have hxt : x ∈ R.e.target := by simpa only [R.target_eq] using hx
  simpa only [R.source_eq] using R.e.map_target hxt

end ClosedRiemannMap

/-- The logarithmic modulus of the actual inverse map, after killing its
unique interior zero, is genuinely C1 on the original closed C2 domain.
The compact set and the function are constructed from the actual map. -/
theorem original_inverse_log_cutoff (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region,
      PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region x)
    (R : ClosedRiemannMap (Perron.domain D hg).region) :
    ∃ (h : E → ℝ) (K : Set E), IsCompact K ∧ K ⊆ D.region ∧
      ContDiffOn ℝ 1 h (closure D.region) ∧ EqOn h 0 (frontier D.region) ∧
      (∀ x ∉ K, h =ᶠ[𝓝 x] (fun y => Real.log ‖R.inverse (J.symm y)‖)) ∧
      (∀ x ∈ D.region, x ∉ K → h x < 0) := by
  let a : E := J (R.forward 0)
  have ha : a ∈ D.region := R.center_mem
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (D.isOpen.mem_nhds ha)
  let β : ContDiffBump a :=
    { rIn := r/4, rOut := r/2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let K : Set E := tsupport β
  have hK : IsCompact K := β.hasCompactSupport
  have hKD : K ⊆ D.region := by
    intro x hx
    change x ∈ tsupport β at hx
    rw [β.tsupport_eq] at hx
    apply hball
    change dist x a < r
    exact (mem_closedBall.mp hx).trans_lt (show β.rOut < r from by change r/2<r; linarith)
  let l : E → ℝ := fun x => Real.log ‖R.inverse (J.symm x)‖
  let h : E → ℝ := fun x => (1-β x)*l x
  have hcenter : a ∈ K := by
    change a ∈ tsupport β
    rw [β.tsupport_eq]
    exact mem_closedBall_self β.rOut_pos.le
  have hnonzero (x : E) (hx : x ∈ closure D.region) (hne : x ≠ a) :
      R.inverse (J.symm x) ≠ 0 := by
    apply R.inverse_ne_zero
    · change J.symm x ∈ closure (J.toHomeomorph ⁻¹' D.region)
      rw [←J.toHomeomorph.preimage_closure]
      change J (J.symm x) ∈ closure D.region
      simpa only [mem_preimage, J.apply_symm_apply] using hx
    · intro he
      apply hne
      simpa only [a,J.apply_symm_apply] using congrArg J he
  have hc0 : h =ᶠ[𝓝 a] (0 : E → ℝ) := by
    filter_upwards [β.eventuallyEq_one] with y hy
    simp only [h,hy,Pi.one_apply,sub_self,zero_mul,Pi.zero_apply]
  have hharm (x : E) (hx : x ∈ D.region) (hne : x ≠ a) :
      ContDiffAt ℝ 2 l x ∧ Laplacian.laplacian l x = 0 := by
    have hm : J.symm x ∈ (Perron.domain D hg).region := by
      change J (J.symm x) ∈ D.region
      simpa only [J.apply_symm_apply] using hx
    have hh := (R.inverse_analyticAt hm).harmonicAt_log_norm
      (hnonzero x (subset_closure hx) hne)
    refine ⟨hh.1.comp x J.symm.toContinuousLinearEquiv.contDiff.contDiffAt,?_⟩
    exact (J.symm.laplacian_comp (fun z => Real.log ‖R.inverse z‖) x).trans
      hh.2.self_of_nhds
  have hi (x : E) (hx : x ∈ D.region) : ContDiffAt ℝ 2 h x := by
    by_cases he : x=a
    · subst x
      exact contDiffAt_const.congr_of_eventuallyEq hc0
    · exact (contDiffAt_const.sub β.contDiffAt).mul (hharm x hx he).1
  have hc : ContinuousOn h (closure D.region) := by
    intro x hx
    by_cases he : x=a
    · subst x
      exact (continuousAt_const.congr_of_eventuallyEq hc0).continuousWithinAt
    · have hl : ContinuousAt l x :=
        ((R.inverse_lipschitz.continuous.comp J.symm.continuous).continuousAt.norm).log
          (norm_ne_zero_iff.mpr (hnonzero x hx he))
      exact (continuousAt_const.sub β.continuous.continuousAt).mul hl |>.continuousWithinAt
  have hz : EqOn h 0 (frontier D.region) := by
    intro x hx
    have hm : J.symm x ∈ frontier (Perron.domain D hg).region := by
      change J.symm x ∈ frontier (J.toHomeomorph ⁻¹' D.region)
      rw [←J.toHomeomorph.preimage_frontier]
      change J (J.symm x) ∈ frontier D.region
      simpa only [mem_preimage,J.apply_symm_apply] using hx
    simp only [h,l,R.inverse_norm_boundary hm,Real.log_one,mul_zero,Pi.zero_apply]
  have heq (x : E) (hx : x ∉ K) : h =ᶠ[𝓝 x] l := by
    have hzβ : (β : E → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    filter_upwards [hzβ] with y hy
    simp only [h,hy,Pi.zero_apply,sub_zero,one_mul]
  have hΔ (x : E) (hx : x ∈ D.region) (hxK : x ∉ K) : Laplacian.laplacian h x=0 := by
    rw [(laplacian_congr_nhds (heq x hxK)).self_of_nhds]
    exact (hharm x hx (fun he => hxK (he ▸ hcenter))).2
  refine ⟨h,K,hK,hKD,
    BoundaryRegularity.compact_laplacian_closed_C1 D hg hc hz hi hK hKD hΔ,hz,heq,?_⟩
  intro x hx hxK
  rw [(heq x hxK).self_of_nhds]
  have hm : J.symm x ∈ (Perron.domain D hg).region := by
    change J (J.symm x) ∈ D.region
    simpa only [J.apply_symm_apply] using hx
  exact Real.log_neg (norm_pos_iff.mpr (hnonzero x (subset_closure hx)
    (fun he => hxK (he ▸ hcenter)))) (mem_ball_zero_iff.mp (R.inverse_mem_disk hm))

end PlanarArxiv.Conformal
