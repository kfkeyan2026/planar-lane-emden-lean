import RadialMassAverage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

def massAverageSlope (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r=0 then 0 else (f r-2*massAverage f r)/r

theorem massAverage_hasDerivAt {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {M : ℝ} (hb : ∀ t ≥ 0, |f t-f 0| ≤ M*t^2) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (massAverage f) (massAverageSlope f r) r := by
  by_cases hz : r=0
  · subst r
    simpa [massAverageSlope] using massAverage_hasDerivAt_zero hf hb
  · simpa only [massAverageSlope,if_neg hz] using
      massAverage_hasDerivAt_pos hf (lt_of_le_of_ne hr (Ne.symm hz))

theorem massAverage_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {M : ℝ} (hb : ∀ t ≥ 0, |f t-f 0| ≤ M*t^2) : ContinuousOn (massAverage f) (Ici 0) :=
  fun _ hr => (massAverage_hasDerivAt hf hb hr).continuousAt.continuousWithinAt

theorem massAverageSlope_bound {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {M : ℝ} (hb : ∀ t ≥ 0, |f t-f 0| ≤ M*t^2) {r : ℝ} (hr : 0 ≤ r) :
    |massAverageSlope f r| ≤ (3*M/2)*r := by
  by_cases hz : r=0
  · simp [hz,massAverageSlope]
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  rw [massAverageSlope,if_neg hz,abs_div,abs_of_pos hrp]
  apply (div_le_iff₀ hrp).mpr
  have hid : f r-2*massAverage f r=(f r-f 0)-2*(massAverage f r-f 0/2) := by ring
  rw [hid]
  have htri : |(f r-f 0)-2*(massAverage f r-f 0/2)| ≤
      |f r-f 0|+|2*(massAverage f r-f 0/2)| := by
    simpa only [sub_zero,zero_sub,abs_neg] using
      abs_sub_le (f r-f 0) 0 (2*(massAverage f r-f 0/2))
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at htri
  have hq := massAverage_quadratic_remainder hf hb r
  nlinarith [hb r hr]

theorem massAverageSlope_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {M : ℝ} (hb : ∀ t ≥ 0, |f t-f 0| ≤ M*t^2) :
    ContinuousOn (massAverageSlope f) (Ici 0) := by
  intro r hr
  by_cases hz : r=0
  · subst r
    change Tendsto (massAverageSlope f) (𝓝[Ici 0] 0) (𝓝 (massAverageSlope f 0))
    rw [show massAverageSlope f 0=0 by simp [massAverageSlope]]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hl : Tendsto (fun r : ℝ => (3*M/2)*r) (𝓝[Ici 0] 0) (𝓝 0) := by
      simpa using ((continuous_id.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds).const_mul (3*M/2)
    apply squeeze_zero' (Eventually.of_forall (fun r => norm_nonneg _)) _ hl
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa only [Real.norm_eq_abs] using massAverageSlope_bound hf hb hr
  · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
    have he : massAverageSlope f =ᶠ[𝓝 r] (fun t => (f t-2*massAverage f t)/t) := by
      filter_upwards [Ioi_mem_nhds hrp] with t ht
      simp only [massAverageSlope,if_neg (ne_of_gt (show 0<t from ht))]
    have hc := ((hf.continuousAt (Ici_mem_nhds hrp)).sub
      ((massAverage_hasDerivAt_pos hf hrp).continuousAt.const_mul 2)).div
      continuousAt_id hz
    exact (hc.congr he.symm).continuousWithinAt

end RadialShooting

#print axioms RadialShooting.massAverage_hasDerivAt
#print axioms RadialShooting.massAverage_continuousOn
#print axioms RadialShooting.massAverageSlope_bound
#print axioms RadialShooting.massAverageSlope_continuousOn
