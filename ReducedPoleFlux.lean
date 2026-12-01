import ReducedCircleFlux

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

def circleAverage (U : ℝ→E) : E :=
  (2*Real.pi)⁻¹ • ∫ θ in -Real.pi..Real.pi,U θ

def circlePoleFlux (R cu cv : ℝ) (U V : ℝ→E) : E :=
  R • ∫ θ in -Real.pi..Real.pi,
    crossStress ((-cu/(2*Real.pi*R)) • circleNormal θ+U θ)
      ((-cv/(2*Real.pi*R)) • circleNormal θ+V θ) (circleNormal θ)

theorem circlePoleFlux_eq {R cu cv : ℝ} (hR : R≠0) {U V : ℝ→E}
    (hU : Continuous U) (hV : Continuous V) :
    circlePoleFlux R cu cv U V =
      (-cu) • circleAverage V+(-cv) • circleAverage U+
        R • ∫ θ in -Real.pi..Real.pi,crossStress (U θ) (V θ) (circleNormal θ) := by
  have hc (c : ℝ) : R*(-c/(2*Real.pi*R))=(-c)*(2*Real.pi)⁻¹ := by
    field_simp
  unfold circlePoleFlux circleAverage
  rw [circle_radial_stress_integral _ _ hU hV]
  simp only [smul_add,smul_smul,hc]

theorem circleAverage_const (u : E) : circleAverage (fun _=>u)=u := by
  unfold circleAverage
  rw [intervalIntegral.integral_const,smul_smul]
  have h : (2*Real.pi)⁻¹*(Real.pi- -Real.pi)=1 := by
    field_simp
    ring
  rw [h,one_smul]

theorem circleAverage_sub_const {U : ℝ→E} (hU : Continuous U) (u : E) :
    circleAverage U-u=circleAverage (fun θ=>U θ-u) := by
  conv_lhs => rw [← circleAverage_const u]
  unfold circleAverage
  rw [intervalIntegral.integral_sub (hU.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),smul_sub]

theorem circleAverage_error_le {U : ℝ→E} (hU : Continuous U) (u : E)
    {δ : ℝ} (hδ : ∀θ,‖U θ-u‖≤δ) : ‖circleAverage U-u‖≤δ := by
  rw [circleAverage_sub_const hU u]
  unfold circleAverage
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (by positivity : 0<2*Real.pi))]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:= -Real.pi) (b:=Real.pi) (fun θ _=>hδ θ)
  have hlen : |Real.pi- -Real.pi|=2*Real.pi := by
    rw [abs_of_pos (by linarith [Real.pi_pos] : 0<Real.pi- -Real.pi)]
    ring
  rw [hlen] at hI
  have hi := mul_le_mul_of_nonneg_left hI (le_of_lt (inv_pos.mpr (by positivity : 0<2*Real.pi)))
  have he : (2*Real.pi)⁻¹*(δ*(2*Real.pi))=δ := by field_simp
  exact hi.trans_eq he

theorem circleStress_integral_norm_le {U V : ℝ→E} {M : ℝ} (hM : 0≤M)
    (hU : ∀θ,‖U θ‖≤M) (hV : ∀θ,‖V θ‖≤M) :
    ‖∫ θ in -Real.pi..Real.pi,crossStress (U θ) (V θ) (circleNormal θ)‖≤
      6*Real.pi*M^2 := by
  have hb (θ : ℝ) : ‖crossStress (U θ) (V θ) (circleNormal θ)‖≤3*M^2 := by
    have h := crossStress_norm_le (U θ) (V θ) (circleNormal θ)
    rw [circleNormal_norm,mul_one] at h
    have hm := mul_le_mul (hU θ) (hV θ) (norm_nonneg _) hM
    nlinarith
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:= -Real.pi) (b:=Real.pi) (fun θ _=>hb θ)
  have hlen : |Real.pi- -Real.pi|=2*Real.pi := by
    rw [abs_of_pos (by linarith [Real.pi_pos] : 0<Real.pi- -Real.pi)]
    ring
  rw [hlen] at hI
  exact hI.trans_eq (by ring)

/-- Quantitative pole stress: all remainders are genuine circle integrals,
and the singular mixed terms have the literal manuscript sign and factor. -/
theorem circlePoleFlux_error_le {R cu cv δ M : ℝ} (hR : 0<R) (hM : 0≤M)
    {U V : ℝ→E} (hU : Continuous U) (hV : Continuous V) (u v : E)
    (hu : ∀θ,‖U θ-u‖≤δ) (hv : ∀θ,‖V θ-v‖≤δ)
    (hUM : ∀θ,‖U θ‖≤M) (hVM : ∀θ,‖V θ‖≤M) :
    ‖circlePoleFlux R cu cv U V-((-cu) • v+(-cv) • u)‖≤
      (|cu|+|cv|)*δ+6*Real.pi*R*M^2 := by
  rw [circlePoleFlux_eq (ne_of_gt hR) hU hV]
  have he : (-cu) • circleAverage V+(-cv) • circleAverage U+
      R • (∫ θ in -Real.pi..Real.pi,crossStress (U θ) (V θ) (circleNormal θ))-
      ((-cu) • v+(-cv) • u) =
      (-cu) • (circleAverage V-v)+(-cv) • (circleAverage U-u)+
      R • (∫ θ in -Real.pi..Real.pi,crossStress (U θ) (V θ) (circleNormal θ)) := by
    simp only [smul_sub]
    abel
  rw [he]
  have h1 : ‖(-cu) • (circleAverage V-v)‖≤|cu| * δ := by
    rw [norm_smul,Real.norm_eq_abs,abs_neg]
    exact mul_le_mul_of_nonneg_left (circleAverage_error_le hV v hv) (abs_nonneg _)
  have h2 : ‖(-cv) • (circleAverage U-u)‖≤|cv| * δ := by
    rw [norm_smul,Real.norm_eq_abs,abs_neg]
    exact mul_le_mul_of_nonneg_left (circleAverage_error_le hU u hu) (abs_nonneg _)
  have h3 : ‖R • (∫ θ in -Real.pi..Real.pi,crossStress (U θ) (V θ) (circleNormal θ))‖≤
      R*(6*Real.pi*M^2) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left (circleStress_integral_norm_le hM hUM hVM) hR.le
  exact ((norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
    (add_le_add (add_le_add h1 h2) h3))).trans_eq (by ring)

end RadialPower.ReducedEquations
