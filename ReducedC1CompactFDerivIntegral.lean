import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

namespace RadialPower.ReducedC1

open Set Filter MeasureTheory Metric
open scoped Topology Interval

theorem compact_interval_parameter_hasFDerivAt
    {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {U : Set X} (hU : IsOpen U) {t0 : X} {a b : ℝ}
    (ht : t0 ∈ U) (hab : a ≤ b)
    (F : X → ℝ → Y)
    (F' : X → ℝ → (X →L[ℝ] Y))
    (hF : ContinuousOn (fun z : X × ℝ => F z.1 z.2) (U ×ˢ Icc a b))
    (hF' : ContinuousOn (fun z : X × ℝ => F' z.1 z.2) (U ×ˢ Icc a b))
    (hd : ∀ t ∈ U, ∀ theta ∈ Icc a b,
      HasFDerivAt (fun s => F s theta) (F' t theta) t) :
    HasFDerivAt (fun t => ∫ theta in a..b, F t theta)
      (∫ theta in a..b, F' t0 theta) t0 := by
  obtain ⟨r, hr, hrU⟩ :
      ∃ r, 0 < r ∧ closedBall t0 r ⊆ U :=
    Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds ht)

  have hcompact : IsCompact (closedBall t0 r ×ˢ Icc a b) :=
    (isCompact_closedBall t0 r).prod isCompact_Icc

  have hrestricted :
      ContinuousOn (fun z : X × ℝ => F' z.1 z.2)
        (closedBall t0 r ×ˢ Icc a b) :=
    hF'.mono (fun z hz => ⟨hrU hz.1, hz.2⟩)

  obtain ⟨M, hM⟩ := hcompact.bddAbove_image hrestricted.norm

  have hbound :
      ∀ t ∈ closedBall t0 r, ∀ theta ∈ Icc a b,
        ‖F' t theta‖ ≤ M := by
    intro t htball theta htheta
    exact hM ⟨(t, theta), ⟨htball, htheta⟩, rfl⟩

  have hslice :
      ∀ t ∈ U, ContinuousOn (F t) (Icc a b) := by
    intro t htU
    exact hF.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun theta htheta => ⟨htU, htheta⟩)

  have hslice' :
      ContinuousOn (F' t0) (Icc a b) :=
    hF'.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun theta htheta => ⟨ht, htheta⟩)

  have hint :
      ∀ t ∈ U, IntervalIntegrable (F t) volume a b := by
    intro t htU
    exact (hslice t htU).intervalIntegrable_of_Icc hab

  have htheta :
      ∀ theta ∈ Ι a b, theta ∈ Icc a b := by
    intro theta hmem
    rw [uIoc_of_le hab] at hmem
    exact ⟨hmem.1.le, hmem.2⟩

  have hmeas :
      ∀ᶠ t in 𝓝 t0,
        AEStronglyMeasurable (F t) (volume.restrict (Ι a b)) :=
    Filter.Eventually.mono (hU.mem_nhds ht)
      (fun t htU => (hint t htU).def'.aestronglyMeasurable)

  have hmeas' :
      AEStronglyMeasurable (F' t0) (volume.restrict (Ι a b)) :=
    (hslice'.intervalIntegrable_of_Icc hab
      (μ := volume)).def'.aestronglyMeasurable

  have hbound_ae :
      ∀ᵐ theta ∂volume.restrict (Ι a b),
        ∀ t ∈ ball t0 r, ‖F' t theta‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with theta hmem
    intro t htball
    exact hbound t (ball_subset_closedBall htball) theta
      (htheta theta hmem)

  have hdiff_ae :
      ∀ᵐ theta ∂volume.restrict (Ι a b),
        ∀ t ∈ ball t0 r,
          HasFDerivAt (fun s => F s theta) (F' t theta) t := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with theta hmem
    intro t htball
    exact hd t (hrU (ball_subset_closedBall htball)) theta
      (htheta theta hmem)

  exact hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := F) (F' := F') (x₀ := t0)
    (s := ball t0 r) (bound := fun _ => M)
    (Metric.ball_mem_nhds t0 hr)
    hmeas
    (hint t0 ht)
    hmeas'
    hbound_ae
    intervalIntegrable_const
    hdiff_ae

end RadialPower.ReducedC1
