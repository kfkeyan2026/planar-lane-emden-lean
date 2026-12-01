import PaperGreenTrial
import PaperClassicalGreenIdentity
import PaperClassicalH01

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear
open scoped Topology ENNReal
namespace PlanarArxiv.GreenOperator
local notation "E" => PlanarPDE.Plane
private abbrev J := complexPlaneIsometry

/-- At the centre of a genuine interior ball, the Perron Green kernel has
the logarithmic lower bound fixed by the distance to the boundary. -/
theorem kernel_center_ball_lower (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {ξ y : E} {δ r : ℝ} (hδ : 0<δ) (hr : 0<r) (hrδ : r≤δ)
    (hin : closedBall ξ (2*δ)⊆D.region) (hy : y∈ball ξ r) (hne : ξ≠y) :
    Real.log (δ/r)/(2*Real.pi) ≤ K D hg (ξ,y) := by
  have hξ : ξ∈D.region := hin (mem_closedBall_self (by positivity))
  have hsub : ball ξ r⊆D.region :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hin
  let A := Perron.domain D hg
  have hm {z : E} (hz : z∈D.region) : J.symm z∈A.region := by
    change J (J.symm z)∈D.region
    rwa [J.apply_symm_apply]
  have hdist z : ‖z-J.symm y‖=‖J z-y‖ := by
    rw [←dist_eq_norm,←J.isometry.dist_eq z (J.symm y),J.apply_symm_apply,dist_eq_norm]
  have hf z (hz : z∈frontier A.region) : J z∈frontier D.region := by
    change z∈J.toHomeomorph ⁻¹' frontier D.region
    rwa [J.toHomeomorph.preimage_frontier]
  have hsep : PDELibNextR7.MovingProjection.Separated A δ (J.symm y) := by
    intro z hz
    have hno : J z∉D.region := by simpa only [D.isOpen.interior_eq] using (hf z hz).2
    have hout : J z∉closedBall ξ (2*δ) := fun h=>hno (hin h)
    rw [mem_closedBall,not_le] at hout
    rw [hdist,←dist_eq_norm]
    have ht := dist_triangle (J z) y ξ
    have hy' := mem_ball.mp hy
    linarith
  have hu z (hz : z∈frontier A.region) : ‖z-J.symm y‖≤radius D := by
    rw [hdist]
    exact (dist_lt_radius D (frontier_subset_closure (hf z hz)) (subset_closure (hsub hy))).le
  have h := (GreenBounds.two_sided A hδ (radius_pos D) hsep hu
    (subset_closure (hm hξ)) (fun he=>hne (J.symm.injective he))).1
  rw [hdist,J.apply_symm_apply] at h
  rw [K,indicator_of_mem (show (ξ,y)∈offDiagonal D from ⟨hξ,hsub hy,hne⟩)]
  apply le_trans _ h
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.log_le_log (div_pos hδ hr)
  apply div_le_div_of_nonneg_left hδ.le
  · exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  · simpa only [←dist_eq_norm,dist_comm] using (mem_ball.mp hy).le

/-- A nonnegative continuous source bounded below on a small interior
ball gives an actual, unshifted lower bound for its Green potential. -/
theorem potential_center_ball_lower (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {ξ : E} {δ r L : ℝ} (hδ : 0<δ) (hr : 0<r) (hrδ : r≤δ)
    (hin : closedBall ξ (2*δ)⊆D.region)
    {f : E→ℝ} (hf : ContinuousOn f (closure D.region))
    (hf0 : ∀y∈D.region,0 ≤ f y) (hL : 0 ≤ L)
    (hLf : ∀y∈ball ξ r,L ≤ f y) :
    (L*r^2/2)*Real.log (δ/r) ≤ potential D hg f ξ := by
  let c := Real.log (δ/r)/(2*Real.pi)
  have hξ : ξ∈D.region := hin (mem_closedBall_self (by positivity))
  have hsub : ball ξ r⊆D.region :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hin
  have hf2 := ClassicalH01.continuous_closed_memLp D hf (2:ENNReal)
  have hr2 : MemLp (fun y=>K D hg (ξ,y)) (2:ENNReal) (volume.restrict D.region) := by
    simpa only [ENNReal.ofReal_ofNat] using (uniform_rows D hg 2 (by norm_num)).memLp ξ
  have hi : IntegrableOn (fun y=>K D hg (ξ,y)*f y) D.region := hr2.integrable_mul hf2
  have hlo : (∫_y in ball ξ r,c*L) ≤ ∫y in ball ξ r,K D hg (ξ,y)*f y := by
    apply integral_mono_ae (integrableOn_const (C:=c*L) (measure_ball_lt_top.ne)) (hi.mono_set hsub)
    filter_upwards [ae_restrict_mem measurableSet_ball,(volume.restrict (ball ξ r)).ae_ne ξ]
      with y hy hyξ
    have hk := kernel_center_ball_lower D hg hδ hr hrδ hin hy (Ne.symm hyξ)
    exact (mul_le_mul_of_nonneg_right hk hL).trans
      (mul_le_mul_of_nonneg_left (hLf y hy) (kernel_bounds D hg hξ (hsub hy)).1)
  have hmono : (∫y in ball ξ r,K D hg (ξ,y)*f y) ≤ potential D hg f ξ := by
    apply setIntegral_mono_set hi
    · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
      exact mul_nonneg (kernel_bounds D hg hξ hy).1 (hf0 y hy)
    · exact Eventually.of_forall hsub
  have hvol : volume.real (ball ξ r)=Real.pi*r^2 := by
    rw [Measure.real,EuclideanSpace.volume_ball_fin_two]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le,
      ENNReal.toReal_ofReal Real.pi_pos.le,mul_comm]
  have heq : (∫_y in ball ξ r,c*L)=(L*r^2/2)*Real.log (δ/r) := by
    rw [setIntegral_const,smul_eq_mul,hvol]
    dsimp [c]
    field_simp
  exact heq ▸ hlo.trans hmono

end PlanarArxiv.GreenOperator
