import EndpointRadiusLittleO

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialShooting.EndpointRadius

/-- This concerns the literal finite-mass profile and the displayed
physical scale. It assumes the original actual O(kappa) correction bound;
no bounded-domain construction or uniform matching estimate is inferred. -/
theorem original_endpoint_radius (p κ ell : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hκ : Tendsto κ atTop atTop)
    (hell : ell =O[atTop] κ)
    (hδ : Tendsto (fun n => physicalScale (p n) (κ n) (ell n)) atTop (𝓝 0)) :
    (∀L ellStar : ℝ,
      Tendsto (fun n => p n/κ n) atTop (𝓝 L) →
      Tendsto (fun n => ell n/κ n) atTop (𝓝 ellStar) →
      0 ≤ L ∧ 0 ≤ L+2*ellStar ∧ ∀R>0,
        Tendsto (fun n => tailFraction (κ n) (R/physicalScale (p n) (κ n) (ell n)))
          atTop (𝓝 (Real.exp (-L-2*ellStar)))) ∧
    (Tendsto (fun n => p n/κ n) atTop atTop → ∀R>0,
      Tendsto (fun n => tailFraction (κ n) (R/physicalScale (p n) (κ n) (ell n))) atTop (𝓝 0)) ∧
    (∀R>0,(Tendsto (fun n => tailFraction (κ n) (R/physicalScale (p n) (κ n) (ell n))) atTop (𝓝 0) ↔
      Tendsto (fun n => p n/κ n) atTop atTop)) ∧
    ((∀R>0,Tendsto (fun n => tailFraction (κ n) (R/physicalScale (p n) (κ n) (ell n))) atTop (𝓝 0)) ↔
      (fun n => κ n*p n) =o[atTop] (fun n => (p n)^2)) ∧
    (∀L : ℝ,Tendsto (fun n => p n/κ n) atTop (𝓝 L) →
      Tendsto (fun n => ell n/κ n) atTop (𝓝 (1/2:ℝ)) → ∀R>0,
      Tendsto (fun n => tailFraction (κ n) (R/physicalScale (p n) (κ n) (ell n))) atTop (𝓝 (Real.exp (-L-1)))) := by
  have hfinite (L ellStar : ℝ) (hL : Tendsto (fun n => p n/κ n) atTop (𝓝 L))
      (he : Tendsto (fun n => ell n/κ n) atTop (𝓝 ellStar)) :
      0 ≤ L ∧ 0 ≤ L+2*ellStar ∧ ∀R>0,
        Tendsto (fun n => tailFraction (κ n) (R/physicalScale (p n) (κ n) (ell n)))
          atTop (𝓝 (Real.exp (-L-2*ellStar))) := by
    have hL0 : 0 ≤ L := ge_of_tendsto hL (by
      filter_upwards [hp.eventually_gt_atTop 0,hκ.eventually_gt_atTop 0] with n hpn hκn
      exact (div_pos hpn hκn).le)
    have hc (R : ℝ) (hR : 0 < R) := actual_tail_fraction_finite_coordinate κ
      (fun n => R/physicalScale (p n) (κ n) (ell n)) hκ (physical_cutoff_tendsto p κ ell hδ hR)
      (physical_coordinate_finite p κ ell hκ hL he hR)
    refine ⟨hL0,(hc 1 zero_lt_one).1,?_⟩
    intro R hR
    simpa only [neg_add_rev,add_comm,sub_eq_add_neg] using (hc R hR).2
  have hiff (R : ℝ) (hR : 0 < R) :
      Tendsto (fun n => tailFraction (κ n) (R/physicalScale (p n) (κ n) (ell n))) atTop (𝓝 0) ↔
        Tendsto (fun n => p n/κ n) atTop atTop :=
    (actual_tail_fraction_zero_iff κ (fun n => R/physicalScale (p n) (κ n) (ell n)) hκ
      (physical_cutoff_tendsto p κ ell hδ hR)).trans (physical_coordinate_infinite_iff p κ ell hp hκ hell hR)
  refine ⟨hfinite,fun ht R hR => (hiff R hR).mpr ht,hiff,?_,?_⟩
  · constructor
    · intro hh
      exact (ratio_infinite_iff_quadratic_littleO p κ hp hκ).mp ((hiff 1 zero_lt_one).mp (hh 1 zero_lt_one))
    · intro hh R hR
      exact (hiff R hR).mpr ((ratio_infinite_iff_quadratic_littleO p κ hp hκ).mpr hh)
  · intro L hL he R hR
    have hh := (hfinite L (1/2) hL he).2.2 R hR
    norm_num only [show (2:ℝ)*(1/2)=1 by norm_num] at hh
    exact hh

end RadialShooting.EndpointRadius
