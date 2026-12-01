import PaperHolderDistributionRegularity
import PaperLogInverseUniformTail
import PaperLogPotentialDistribution
import PaperLogPotentialLocalLipschitz

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal ENNReal

namespace PlanarArxiv.LogInverse

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem fixedPoint_source_bound
    {b v : E → ℝ} {C M m : ℝ} (hC : 0 ≤ C)
    (hb : ∀ y, |b y| ≤ C * (1 + ‖y‖) ^ (-m))
    (hv : ∀ y, |v y| ≤ M * ell y) (y : E) :
    |b y * v y| ≤ (C * M) * (1 + ‖y‖) ^ (-m) * ell y := by
  rw [abs_mul]
  calc
    |b y| * |v y| ≤ (C * (1 + ‖y‖) ^ (-m)) * (M * ell y) :=
      mul_le_mul (hb y) (hv y) (abs_nonneg _)
        (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))
    _ = _ := by ring

private theorem fixedPoint_product_holder
    {b v : E → ℝ} (hb : ContDiff ℝ 1 b) (hv : Continuous v)
    {R : ℝ} {L : ℝ≥0} (hvL : LipschitzOnWith L v (ball (0 : E) R))
    {x : E} (hx : x ∈ ball (0 : E) R) :
    ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ≥0,
      HolderOnWith K (1 / 2 : ℝ≥0) (fun y => b y * v y) (ball x r) := by
  have hdb : Continuous (fderiv ℝ b) :=
    hb.continuous_fderiv (by norm_num)
  have hnear : ∀ᶠ y in 𝓝 x,
      y ∈ ball (0 : E) R ∧
      ‖fderiv ℝ b y‖ < ‖fderiv ℝ b x‖ + 1 ∧
      |b y| < |b x| + 1 ∧ |v y| < |v x| + 1 := by
    filter_upwards [
      isOpen_ball.mem_nhds hx,
      (isOpen_lt hdb.norm continuous_const).mem_nhds
        (show ‖fderiv ℝ b x‖ < ‖fderiv ℝ b x‖ + 1 by linarith),
      (isOpen_lt hb.continuous.abs continuous_const).mem_nhds
        (show |b x| < |b x| + 1 by linarith),
      (isOpen_lt hv.abs continuous_const).mem_nhds
        (show |v x| < |v x| + 1 by linarith)] with y hy hd hyb hyv
    exact ⟨hy, hd, hyb, hyv⟩
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hnear
  let r := min δ (1 / 2 : ℝ)
  have hr : 0 < r := lt_min hδ (by norm_num)
  have hrδ : r ≤ δ := min_le_left _ _
  have hrhalf : r ≤ 1 / 2 := min_le_right _ _
  have hloc {y : E} (hy : y ∈ ball x r) :
      y ∈ ball (0 : E) R ∧
      ‖fderiv ℝ b y‖ < ‖fderiv ℝ b x‖ + 1 ∧
      |b y| < |b x| + 1 ∧ |v y| < |v x| + 1 :=
    hδsub (mem_ball.mpr ((mem_ball.mp hy).trans_le hrδ))
  let D : ℝ := ‖fderiv ℝ b x‖ + 1
  let B : ℝ := |b x| + 1
  let V : ℝ := |v x| + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hL : 0 ≤ (L : ℝ) := L.coe_nonneg
  let P : ℝ := B * (L : ℝ) + V * D
  have hP : 0 ≤ P := add_nonneg (mul_nonneg hB hL) (mul_nonneg hV hD)
  let KNN : NNReal := ⟨P,hP⟩
  refine ⟨r, hr, KNN, ?_⟩
  intro y hy z hz
  have hbYZ : |b y - b z| ≤ D * dist y z := by
    have h :=
      (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
        (fun w _ => hb.differentiable (by norm_num) w)
        (fun w hw => (hloc hw).2.1.le) hz hy
    simpa only [Real.norm_eq_abs, dist_eq_norm] using h
  have hvYZ : |v y - v z| ≤ (L : ℝ) * dist y z := by
    simpa only [Real.dist_eq] using
      hvL.dist_le_mul y (hloc hy).1 z (hloc hz).1
  have hprod : dist (b y * v y) (b z * v z) ≤ P * dist y z := by
    rw [Real.dist_eq, show b y * v y - b z * v z =
      b y * (v y - v z) + (b y - b z) * v z by ring]
    calc
      |b y * (v y - v z) + (b y - b z) * v z| ≤
          |b y * (v y - v z)| + |(b y - b z) * v z| := abs_add_le _ _
      _ ≤ B * ((L : ℝ) * dist y z) + (D * dist y z) * V := by
        simp only [abs_mul]
        exact add_le_add
          (mul_le_mul (hloc hy).2.2.1.le hvYZ (abs_nonneg _) hB)
          (mul_le_mul hbYZ (hloc hz).2.2.2.le (abs_nonneg _)
            (mul_nonneg hD dist_nonneg))
      _ = P * dist y z := by dsimp [P]; ring
  have hd1 : dist y z ≤ 1 := by
    have htri := dist_triangle y x z
    rw [dist_comm x z] at htri
    linarith [mem_ball.mp hy, mem_ball.mp hz]
  have hpow : dist y z ≤ dist y z ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have hs := Real.sq_sqrt (dist_nonneg (x := y) (y := z))
    have hs0 := Real.sqrt_nonneg (dist y z)
    by_contra! h
    nlinarith [mul_nonneg (dist_nonneg (x := y) (y := z)) (sub_nonneg.mpr hd1)]
  have hreal := hprod.trans (mul_le_mul_of_nonneg_left hpow hP)
  change edist (b y * v y) (b z * v z) ≤
    (KNN : ℝ≥0∞) * edist y z ^ ((1 / 2 : ℝ≥0) : ℝ)
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
  rw [hhalf, edist_dist, edist_dist,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_coe_nnreal]
  change ENNReal.ofReal (dist (b y*v y) (b z*v z)) ≤
    ENNReal.ofReal P * ENNReal.ofReal (dist y z^(1/2:ℝ))
  rw [← ENNReal.ofReal_mul hP]
  exact ENNReal.ofReal_le_ofReal hreal

private theorem fixedPoint_component_classical
    {u b v : E → ℝ} (hu : Continuous u) (hb : ContDiff ℝ 1 b)
    (hv : Continuous v)
    (heq : ∀ y, u y = bridgePotential (fun z => b z * v z) y)
    (hlip : ∀ R : ℝ, 0 < R → ∃ L : ℝ≥0, LipschitzOnWith L v (ball (0 : E) R))
    (hdist : ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ y : E, bridgePotential (fun z => b z * v z) y *
        Laplacian.laplacian φ y) =
      -(∫ y : E, (b y * v y) * φ y)) :
    ∀ x : E, ContDiffAt ℝ 2 u x ∧ -Laplacian.laplacian u x = b x * v x := by
  intro x
  let R := ‖x‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hx : x ∈ ball (0 : E) R := by
    rw [mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  obtain ⟨L, hL⟩ := hlip R hR
  obtain ⟨r, hr, K, hK⟩ := fixedPoint_product_holder hb hv hL hx
  have hlocal : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ ball x r →
      (∫ y in ball x r, u y * Laplacian.laplacian φ y) =
      -(∫ y in ball x r, (b y * v y) * φ y) := by
    intro φ hφ hc hs
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => by
        have hz : Laplacian.laplacian φ y = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hy
            (hs (DifferentialGeometry.Analysis.tsupport_laplacian_subset φ h)))
        rw [hz, mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by
          have hz : φ y = 0 :=
            image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))
          rw [hz, mul_zero])]
    simp_rw [heq]
    exact hdist φ (hφ.of_le (by norm_cast : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) hc
  exact PlanarArxiv.SchauderBridge.continuous_holder_distribution_classical
    isOpen_ball hu (by norm_num : (0 : ℝ≥0) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ≥0) < 1) hK hlocal x (mem_ball_self hr)

theorem bridgePotential_fixedPoint_regularity
    {m C M : ℝ} (hm : 2 < m) (hC : 0 ≤ C) (hM : 0 ≤ M)
    {b1 b2 f g : E → ℝ}
    (hb1 : ContDiff ℝ 1 b1) (hb2 : ContDiff ℝ 1 b2)
    (hb1dec : ∀ y, |b1 y| ≤ C * (1 + ‖y‖) ^ (-m))
    (hb2dec : ∀ y, |b2 y| ≤ C * (1 + ‖y‖) ^ (-m))
    (hf : Continuous f) (hg : Continuous g)
    (hfgrowth : ∀ y, |f y| ≤ M * ell y)
    (hggrowth : ∀ y, |g y| ≤ M * ell y)
    (hfeq : ∀ y, f y = bridgePotential (fun z => b1 z * g z) y)
    (hgeq : ∀ y, g y = bridgePotential (fun z => b2 z * f z) y) :
    ContDiff ℝ 2 f ∧ ContDiff ℝ 2 g ∧
      (∀ x, -Laplacian.laplacian f x = b1 x * g x) ∧
      (∀ x, -Laplacian.laplacian g x = b2 x * f x) := by
  obtain ⟨K, hK, htail⟩ := PaperLogInverseUniformTailPrerequisites m hm
  have hCM : 0 ≤ C * M := mul_nonneg hC hM
  have hCMK : 0 ≤ C * M * K := mul_nonneg hCM hK.le
  have hq1 : AEStronglyMeasurable (fun y => b1 y * g y) volume :=
    (hb1.continuous.mul hg).aestronglyMeasurable
  have hq2 : AEStronglyMeasurable (fun y => b2 y * f y) volume :=
    (hb2.continuous.mul hf).aestronglyMeasurable
  obtain ⟨hi1, hw1, hbound1⟩ := htail (C * M) (fun y => b1 y * g y) hCM hq1
    (Filter.Eventually.of_forall (fixedPoint_source_bound hC hb1dec hggrowth))
  obtain ⟨hi2, hw2, hbound2⟩ := htail (C * M) (fun y => b2 y * f y) hCM hq2
    (Filter.Eventually.of_forall (fixedPoint_source_bound hC hb2dec hfgrowth))
  have hfL (R : ℝ) (hR : 0 < R) :
      ∃ L : ℝ≥0, LipschitzOnWith L f (ball (0 : E) R) := by
    rw [funext hfeq]
    exact bridgePotential_lipschitzOnWith_ball _ hq1 hi1 _ hCMK hbound1 hw1 R hR
  have hgL (R : ℝ) (hR : 0 < R) :
      ∃ L : ℝ≥0, LipschitzOnWith L g (ball (0 : E) R) := by
    rw [funext hgeq]
    exact bridgePotential_lipschitzOnWith_ball _ hq2 hi2 _ hCMK hbound2 hw2 R hR
  have hfclass := fixedPoint_component_classical hf hb1 hg hfeq hgL
    (fun φ hφ hc => (bridgePotential_distribution
      _ hq1 hi1 _ hCMK hbound1 hw1 φ hφ hc).2.2)
  have hgclass := fixedPoint_component_classical hg hb2 hf hgeq hfL
    (fun φ hφ hc => (bridgePotential_distribution
      _ hq2 hi2 _ hCMK hbound2 hw2 φ hφ hc).2.2)
  exact ⟨contDiff_iff_contDiffAt.mpr (fun x => (hfclass x).1),
    contDiff_iff_contDiffAt.mpr (fun x => (hgclass x).1),
    fun x => (hfclass x).2, fun x => (hgclass x).2⟩

end PlanarArxiv.LogInverse
