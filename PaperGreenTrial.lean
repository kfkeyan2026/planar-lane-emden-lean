import PaperGreenOperator
import GreenQuotientTrialNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Metric Filter
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear
open PlanarPDE.GreenQuotient
open scoped Topology ENNReal
namespace PlanarArxiv.GreenOperator
local notation "P" => EuclideanSpace ℝ (Fin 2)
private abbrev J := complexPlaneIsometry
variable (D : PlanarPDE.Domain) (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)

theorem kernel_ball_lower {c x y : P} {R ε : ℝ} (hR : 0<R) (hε : 0<ε)
    (hle : ε≤R) (hin : closedBall c (4*R)⊆D.region)
    (hx : x∈ball c ε) (hy : y∈ball c ε) (hne : x≠y) :
    Real.log (R/ε)/(2*Real.pi) ≤ K D hg (x,y) := by
  have hsub : ball c ε⊆D.region :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hin
  let A := Perron.domain D hg
  have hm {z : P} (hz : z∈D.region) : J.symm z∈A.region := by
    change J (J.symm z)∈D.region
    rwa [J.apply_symm_apply]
  have hdist z : ‖z-J.symm y‖=‖J z-y‖ := by
    rw [←dist_eq_norm,←J.isometry.dist_eq z (J.symm y),J.apply_symm_apply,dist_eq_norm]
  have hf z (hz : z∈frontier A.region) : J z∈frontier D.region := by
    change z∈J.toHomeomorph ⁻¹' frontier D.region
    rwa [J.toHomeomorph.preimage_frontier]
  have hsep : PDELibNextR7.MovingProjection.Separated A (2*R) (J.symm y) := by
    intro z hz
    have hno : J z∉D.region := by simpa only [D.isOpen.interior_eq] using (hf z hz).2
    have hout : J z ∉ closedBall c (4*R) := fun h=>hno (hin h)
    rw [mem_closedBall,not_le] at hout
    rw [hdist,←dist_eq_norm]
    have ht := dist_triangle (J z) y c
    have hy' := mem_ball.mp hy
    linarith
  have hu z (hz : z∈frontier A.region) : ‖z-J.symm y‖≤radius D := by
    rw [hdist]
    exact (dist_lt_radius D (frontier_subset_closure (hf z hz)) (subset_closure (hsub hy))).le
  have h := (GreenBounds.two_sided A (by positivity : 0<2*R) (radius_pos D) hsep hu
    (subset_closure (hm (hsub hx))) (fun he=>hne (J.symm.injective he))).1
  have hd : ‖x-y‖ < 2*ε := by
    rw [←dist_eq_norm]
    have ht := dist_triangle x c y
    have hx' := mem_ball.mp hx
    have hy' := mem_ball.mp hy
    rw [dist_comm c y] at ht
    linarith
  have hnorm : 0<‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [hdist,J.apply_symm_apply] at h
  have hw : (x,y)∈offDiagonal D := ⟨hsub hx,hsub hy,hne⟩
  rw [K,indicator_of_mem hw]
  apply le_trans _ h
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.log_le_log (div_pos hR hε)
  apply (div_le_div_iff₀ hε hnorm).mpr
  nlinarith [mul_lt_mul_of_pos_left hd hR]

theorem potential_ball_lower {c : P} {R ε : ℝ} (hR : 0<R) (hε : 0<ε) (hle : ε≤R)
    (hin : closedBall c (4*R)⊆D.region) {x : P} (hx : x∈ball c ε) :
    Real.log (R/ε)/(2*Real.pi) ≤ potential D hg (normalizedBallSource c ε) x := by
  let f := normalizedBallSource c ε
  let L := Real.log (R/ε)/(2*Real.pi)
  have hsub : ball c ε⊆D.region :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hin
  have hm : Measurable f := measurable_const.indicator measurableSet_ball
  let : IsFiniteMeasure (volume.restrict D.region) := isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  have hprod := (potential_estimate D hg (by norm_num : (2:ℝ)≤2) hm
    ((normalizedBallSource_memLp_top c ε D.region).mono_exponent le_top) (hsub hx)).1
  have hl : IntegrableOn (fun y=>L*f y) D.region :=
    (normalizedBallSource_integrable c ε).integrableOn.const_mul L
  calc
    _ = ∫ y in D.region,L*f y := by
      rw [integral_const_mul,normalizedBallSource_mass c hε hsub,mul_one]
    _ ≤ _ := by
      apply integral_mono_ae hl hprod
      filter_upwards [(volume.restrict D.region).ae_ne x] with y hne
      by_cases hy : y∈ball c ε
      · exact mul_le_mul_of_nonneg_right (kernel_ball_lower D hg hR hε hle hin hx hy (Ne.symm hne))
          (normalizedBallSource_nonneg c ε y)
      · simp only [f,normalizedBallSource,indicator_of_notMem hy,mul_zero,le_refl]

end PlanarArxiv.GreenOperator
