import LinearPlaneSliceData
import LinearHilbertUniformDataMajorant
import LinearHilbertFourierLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.ProjectedLinear
local notation "μ" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

/-- Zero mass on every line gives true planar integrability of the actual
slice Hilbert transform. All slice bounds come from the same compact datum. -/
theorem sliceHilbert_zero_mean_integrable {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hz : ∀ a : ℝ, (∫ t : ℝ, f (a,t)) = 0) :
    Integrable (sliceHilbert f) μ := by
  obtain ⟨A,K,L,hA,hK,hL,hs,hd,hm,hvan⟩ := compact_plane_slice_uniform_data hf hfc
  obtain ⟨B,hB,hBb⟩ := regularizedHilbert_uniform_data_majorant hA hK hL
  have hbound (a t : ℝ) : ‖sliceHilbert f (a,t)‖ ≤ B/(1+t^2) := by
    have hfa : ContDiff ℝ 1 (fun t : ℝ => f (a,t)) :=
      hf.comp (contDiff_const.prodMk contDiff_id)
    have ht := (regularizedHilbert_tendsto hfa (compactSupport_real_slice hfc a) t).norm
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hBb _ hfa (compactSupport_real_slice hfc a) (hz a) (hs a) (hd a) (hm a) y hy t
  let g : ℝ → ℝ := (Icc (-A) A).indicator (fun _ => (1 : ℝ))
  have hgi : Integrable g (volume : Measure ℝ) :=
    (integrable_indicator_iff measurableSet_Icc).2 continuous_const.integrableOn_Icc
  have hbi : Integrable (fun t : ℝ => B/(1+t^2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul B
  apply (hgi.mul_prod hbi).mono'
    (sliceHilbert_stronglyMeasurable hf.continuous).aestronglyMeasurable
  filter_upwards [] with z
  by_cases ha : z.1 ∈ Icc (-A) A
  · change ‖sliceHilbert f z‖ ≤ g z.1 * (B/(1+z.2^2))
    rw [show g z.1 = 1 from indicator_of_mem ha _, one_mul]
    exact hbound z.1 z.2
  · have haa : A ≤ |z.1| := le_of_not_ge (fun hh => ha (abs_le.mp hh))
    have hzero : sliceHilbert f z = 0 := by
      simp [sliceHilbert,hilbertTransform,symmetricHilbertIntegral,hvan z.1 haa]
    simp [hzero,g,ha]

end RadialPower.ProjectedLinear
