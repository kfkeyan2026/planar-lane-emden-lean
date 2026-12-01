import FinitePowerLogGrowth

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

namespace PlanarRadial

theorem weighted_small_of_compact {g : ℝ → ℝ}
    (hg : IntegrableOn (fun t => radialSourceWeight t*g t) (Ioi 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R η : ℝ, 1 ≤ R ∧ 0 < η ∧ ∀ f : ℝ → ℝ,
      ContinuousOn f (Ici 0) → (∀ t > 0, 0 ≤ f t) →
      (∀ t > 0, f t ≤ g t) → (∀ t ∈ Icc 0 R, f t ≤ η) →
      IntegrableOn (fun t => radialSourceWeight t*f t) (Ioi 0) ∧
        (∫ t in Ioi 0,radialSourceWeight t*f t) ≤ ε := by
  have hlim : Tendsto (fun R : ℝ => ∫ t in Ioi R,radialSourceWeight t*g t) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  obtain ⟨R,hR,hRt⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (hlim.eventually (eventually_lt_nhds (show (0:ℝ) < ε/2 by linarith)))).exists
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  let H := ∫ t in 0..R,radialSourceWeight t
  have hH : 0 ≤ H := intervalIntegral.integral_nonneg hR0
    (fun t ht => radialSourceWeight_nonneg ht.1)
  let η := ε/(2*(H+1))
  have hη : 0 < η := div_pos hε (by positivity)
  have hηH : η*H ≤ ε/2 := by
    have hx : η*(2*(H+1))=ε := div_mul_cancel₀ ε (by positivity)
    nlinarith
  refine ⟨R,η,hR,hη,?_⟩
  intro f hf hf0 hfg hsmall
  have hfi : IntegrableOn (fun t => radialSourceWeight t*f t) (Ioi 0) := by
    apply hg.mono' (((radialSourceWeight_continuous.continuousOn.mul hf).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change ‖radialSourceWeight t*f t‖ ≤ radialSourceWeight t*g t
    rw [Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (radialSourceWeight_nonneg (le_of_lt ht)) (hf0 t ht))]
    exact mul_le_mul_of_nonneg_left (hfg t ht) (radialSourceWeight_nonneg (le_of_lt ht))
  have htfi := hfi.mono_set (Ioi_subset_Ioi hR0)
  have htgi := hg.mono_set (Ioi_subset_Ioi hR0)
  have htail : (∫ t in Ioi R,radialSourceWeight t*f t) < ε/2 := by
    apply lt_of_le_of_lt (integral_mono_ae htfi htgi ?_) hRt
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_of_le_of_lt hR0 ht
    exact mul_le_mul_of_nonneg_left (hfg t ht0) (radialSourceWeight_nonneg ht0.le)
  have hlocal : (∫ t in 0..R,radialSourceWeight t*f t) ≤ η*H := by
    calc
      _ ≤ ∫ t in 0..R,radialSourceWeight t*η := by
        apply intervalIntegral.integral_mono_on hR0
          (((radialSourceWeight_continuous.continuousOn.mul hf).mono
            (fun _ ht => ht.1)).intervalIntegrable_of_Icc hR0)
          ((radialSourceWeight_continuous.mul continuous_const).intervalIntegrable _ _)
        intro t ht
        exact mul_le_mul_of_nonneg_left (hsmall t ht) (radialSourceWeight_nonneg ht.1)
      _ = η*H := by rw [intervalIntegral.integral_mul_const]; dsimp [H]; ring
  refine ⟨hfi,?_⟩
  have hsplit := intervalIntegral.integral_interval_add_Ioi hfi htfi
  linarith

end PlanarRadial

#print axioms PlanarRadial.weighted_small_of_compact
