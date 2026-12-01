import DiskEndpointInnerPhysicalDensity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner

theorem central_source_le_one (z : Exponents) {r : ℝ} (hr : 0 ≤ r) :
    powerSource (exponentQ z) (centralZ z r) ≤ 1 :=
  (powerSource_le_exp (zero_lt_one.trans z.2.2) _).trans
    (Real.exp_le_one_iff.mpr ((actualNormalizedSolution z).central_bounds (centralTau_pos z).le r hr).1)

/-- Uniform small-radius control includes the logarithmic singularity.
The denominator is the true source mass, bounded below internally. -/
theorem actual_normalized_logarithmic_origin_tight :
    ∀ε : ℝ,0 < ε → ∃δ : ℝ,0 < δ ∧ δ ≤ 1 ∧ ∀z : Exponents,
      (∫r in 0..δ,radialSourceWeight r*powerSource (exponentQ z) (centralZ z r))/centralJ z < ε := by
  intro ε hε
  have hc := intervalIntegral.continuous_primitive
    (fun a b : ℝ => radialSourceWeight_continuous.intervalIntegrable (μ:=volume) a b) 0
  have ht : Tendsto (fun δ : ℝ => ∫r in 0..δ,radialSourceWeight r) (𝓝 0) (𝓝 (0:ℝ)) := by
    simpa only [intervalIntegral.integral_same] using hc.continuousAt.tendsto (x:=0)
  have he : ∀ᶠδ : ℝ in 𝓝 0,(∫r in 0..δ,radialSourceWeight r) < ε*(3/8) :=
    ht.eventually (gt_mem_nhds (mul_pos hε (by norm_num)))
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp he
  let δ := min (ρ/2) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδρ : δ < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hs := hball (show δ∈Metric.ball (0:ℝ) ρ by simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hδ] using hδρ)
  refine ⟨δ,hδ,hδ1,?_⟩
  intro z
  have hJ : 0 < centralJ z := lt_of_lt_of_le (by norm_num : (0:ℝ)<3/8) (actual_centralJ_lower z)
  apply (div_lt_iff₀ hJ).mpr
  have hf := (radialSourceWeight_continuous.continuousOn.mul (actual_source_continuous z)).mono
    (show Icc (0:ℝ) δ ⊆ Ici 0 from fun _ hr => hr.1)
  calc
    _ ≤ ∫r in 0..δ,radialSourceWeight r := by
      apply intervalIntegral.integral_mono_on hδ.le (ContinuousOn.intervalIntegrable_of_Icc hδ.le hf)
        (radialSourceWeight_continuous.intervalIntegrable 0 δ)
      intro r hr
      exact mul_le_of_le_one_right (radialSourceWeight_nonneg hr.1) (central_source_le_one z hr.1)
    _ < ε*(3/8) := hs
    _ ≤ ε*centralJ z := mul_le_mul_of_nonneg_left (actual_centralJ_lower z) hε.le

theorem actual_normalized_logarithmic_tail_tight (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop) :
    ∀ε>0,∃R≥1,∀ᶠn in atTop,
      (∫r in Ioi R,radialSourceWeight r*powerSource (exponentQ (z n)) (centralZ (z n) r))/centralJ (z n) < ε := by
  intro ε hε
  obtain ⟨R,hR,ht⟩ := actual_logarithmic_tail_tight z hp hq hr (ε*(3/8)) (mul_pos hε (by norm_num))
  refine ⟨R,hR,ht.mono ?_⟩
  intro n hn
  have hJ : 0 < centralJ (z n) := lt_of_lt_of_le (by norm_num : (0:ℝ)<3/8) (actual_centralJ_lower (z n))
  exact (div_lt_iff₀ hJ).mpr (hn.trans_le (mul_le_mul_of_nonneg_left (actual_centralJ_lower (z n)) hε.le))

end DiskEndpointInner
