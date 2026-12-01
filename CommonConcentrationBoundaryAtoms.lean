import NormalizedBoundaryOriginalStatement
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.CommonConcentration
open NormalizedBoundary

/-- The literal normalized power measure inherits an actual density bound
on an arbitrary measurable physical set of finite area. -/
theorem domain_power_probability_local_density (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀ x ∈ D.region, 0 < w x)
    {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) {S : Set Plane}
    (hS : MeasurableSet S) (hfin : volume S ≠ ∞)
    (hden : ∀ x ∈ S ∩ D.region,
      (w x)^b/(∫y in D.region,(w y)^b) ≤ γ⁻¹) :
    (domainPowerClosureProbability D w hw hpos b hb : Measure (closure D.region)).real
      (Subtype.val ⁻¹' S) ≤ volume.real S / γ := by
  rw [domainPowerClosureProbability_real_apply D hw hpos hb
    (measurable_subtype_coe hS)]
  have heq : (Subtype.val '' (Subtype.val ⁻¹' S : Set (closure D.region))) ∩ D.region =
      S ∩ D.region := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hx⟩
      exact ⟨hy,hx⟩
    · rintro ⟨hxS,hx⟩
      exact ⟨⟨⟨x,subset_closure hx⟩,hxS,rfl⟩,hx⟩
  rw [heq,←integral_div]
  have hfinI : volume (S ∩ D.region) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have hi := (domain_positive_power_integrable D hw hb).mono_set (inter_subset_right (s := S))
  calc
    (∫x in S ∩ D.region,(w x)^b/(∫y in D.region,(w y)^b)) ≤
        ∫_x in S ∩ D.region,γ⁻¹ :=
      setIntegral_mono_on (hi.div_const _) (integrableOn_const hfinI)
        (hS.inter D.isOpen.measurableSet) hden
    _ = volume.real (S ∩ D.region)/γ := by
      rw [setIntegral_const,smul_eq_mul,div_eq_mul_inv]
    _ ≤ volume.real S/γ := div_le_div_of_nonneg_right
      (ENNReal.toReal_mono hfin (measure_mono inter_subset_left)) hγ.le

/-- A locally uniform planar density bound excludes atoms in the actual weak
limit. The shrinking-ball area is computed, not assumed. -/
theorem weak_probability_no_atom_of_ball_density
    (D : Domain) {μn : ℕ → ProbabilityMeasure (closure D.region)}
    {μ : ProbabilityMeasure (closure D.region)} (hweak : Tendsto μn atTop (𝓝 μ))
    (a : closure D.region) {γ r₀ : ℝ} (hγ : 0 < γ) (hr₀ : 0 < r₀)
    (hbound : ∀ n r, 0 < r → r < r₀ →
      (μn n : Measure (closure D.region)).real (ball a r) ≤
        volume.real (ball (a : Plane) r)/γ) :
    (μ : Measure (closure D.region)) {a} = 0 := by
  have hlin : ∀ n r, 0 < r → r < min r₀ 1 →
      (μn n : Measure (closure D.region)).real {x | dist x a < r} ≤ (Real.pi/γ)*r := by
    intro n r hr hrr
    have hrr₀ : r < r₀ := hrr.trans_le (min_le_left _ _)
    have hr1 : r ≤ 1 := hrr.le.trans (min_le_right _ _)
    have hvol : volume.real (ball (a : Plane) r)=Real.pi*r^2 := by
      rw [Measure.real,EuclideanSpace.volume_ball_fin_two]
      simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le,
        ENNReal.toReal_ofReal Real.pi_pos.le,mul_comm]
    have h := hbound n r hr hrr₀
    rw [hvol] at h
    change (μn n : Measure (closure D.region)).real (ball a r) ≤ _
    refine h.trans ?_
    have hs : r^2 ≤ r := by nlinarith
    calc
      Real.pi*r^2/γ ≤ Real.pi*r/γ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs Real.pi_pos.le) hγ.le
      _ = (Real.pi/γ)*r := by ring
  have hz := probability_weak_limit_zero_level (continuous_id.dist continuous_const)
    hweak (div_pos Real.pi_pos hγ).le (lt_min hr₀ (by norm_num)) hlin
  have hset : {x : closure D.region | dist x a = 0} = {a} := by
    ext x
    simp only [mem_ofPred_eq,dist_eq_zero,mem_singleton_iff]
  simpa only [id_eq,hset] using hz

/-- Every point in a fixed boundary strip is atom-free for weak limits of
the same sequence of normalized powers, even with all functions and powers
varying. This is stronger than merely excluding the frontier. -/
theorem normalized_power_weak_limit_no_atom_in_strip (D : Domain)
    (w : ℕ → Plane → ℝ)
    (hw : ∀ n, ContinuousOn (w n) (closure D.region))
    (hpos : ∀ n, ∀ x ∈ D.region, 0 < w n x)
    (b : ℕ → ℝ) (hb : ∀ n, 0 < b n)
    {δ γ : ℝ} (hγ : 0 < γ)
    (hden : ∀ n, ∀ x ∈ interiorBoundaryLayer D.region (2*δ),
      (w n x)^(b n)/(∫y in D.region,(w n y)^(b n)) ≤ γ⁻¹)
    {μ : ProbabilityMeasure (closure D.region)}
    (hweak : Tendsto (fun n => domainPowerClosureProbability D (w n) (hw n) (hpos n) (b n) (hb n))
      atTop (𝓝 μ)) (a : closure D.region)
    (ha : infDist (a : Plane) (frontier D.region) < 2*δ) :
    (μ : Measure (closure D.region)) {a} = 0 := by
  have hO : IsOpen {x : Plane | infDist x (frontier D.region)<2*δ} :=
    isOpen_lt (continuous_infDist_pt _) continuous_const
  obtain ⟨r₀,hr₀,hball⟩ := Metric.isOpen_iff.mp hO _ ha
  apply weak_probability_no_atom_of_ball_density D hweak a hγ hr₀
  intro n r hr hrr
  have hdenr : ∀ x ∈ ball (a : Plane) r ∩ D.region,
      (w n x)^(b n)/(∫y in D.region,(w n y)^(b n)) ≤ γ⁻¹ := by
    intro x hx
    exact hden n x ⟨hx.2,hball (ball_subset_ball hrr.le hx.1)⟩
  have h := domain_power_probability_local_density D (hw n) (hpos n) (hb n) hγ
    measurableSet_ball measure_ball_ne_top hdenr
  have hset : (Subtype.val ⁻¹' ball (a : Plane) r : Set (closure D.region)) = ball a r := by
    ext x
    rfl
  rwa [hset] at h

end PlanarPDE.CommonConcentration
