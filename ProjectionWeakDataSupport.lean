import ProjectionWeakAlgebra
import ProjectionLogBoundaryDatum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionWeak
open ProjectionSpatial

/-- Agreement off an interior closed ball proves the actual zero trace
approximation property; no trace equality is assumed as a substitute. -/
theorem contDiff_difference_memH01 {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {f g : Plane → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {ξ : Plane} {r : ℝ} (hball : Metric.closedBall ξ r ⊆ Ω)
    (heq : EqOn f g (Metric.closedBall ξ r)ᶜ) :
    DeGiorgi.MemH01 (fun x => f x-g x) Ω := by
  have hs : Function.support (fun x => f x-g x) ⊆ Metric.closedBall ξ r := by
    intro x hx
    by_contra h
    exact hx (sub_eq_zero.mpr (heq h))
  have hts : tsupport (fun x => f x-g x) ⊆ Metric.closedBall ξ r :=
    closure_minimal hs Metric.isClosed_closedBall
  have hcompact : HasCompactSupport (fun x => f x-g x) :=
    (isCompact_closedBall ξ r).of_isClosed_subset isClosed_closure hts
  have hw := contDiff_one_memW1p_two hΩ hΩb (hf.sub hg)
  simpa using DeGiorgi.memW01p_of_memW1p_of_tsupport_subset hΩ (by norm_num : (1:ℝ)<2)
    (by simpa using hw) hcompact (hts.trans hball)

/-- The weak logarithmic replacement is independent, a.e., of the positive
cutoff radius used to lift its boundary datum. -/
theorem weak_logarithmic_radius_independent {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {ξ : Plane} {d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (hbd : Metric.ball ξ d ⊆ Ω) (hbe : Metric.ball ξ e ⊆ Ω)
    {H K : Plane → ℝ} (hH : IsWeakHarmonic Ω H) (hK : IsWeakHarmonic Ω K)
    (hHd : DeGiorgi.MemH01 (fun x => H x-logBoundaryDatum ξ d hd x) Ω)
    (hKe : DeGiorgi.MemH01 (fun x => K x-logBoundaryDatum ξ e he x) Ω) :
    H =ᵐ[volume.restrict Ω] K := by
  have hb : Metric.ball ξ (max d e) ⊆ Ω := by
    rcases le_total d e with h | h
    · simpa only [max_eq_right h] using hbe
    · simpa only [max_eq_left h] using hbd
  have hmax : 0 < max d e := hd.trans_le (le_max_left _ _)
  have hcb : Metric.closedBall ξ (max d e/2) ⊆ Ω :=
    (Metric.closedBall_subset_ball (by linarith : max d e/2 < max d e)).trans hb
  have hdata := contDiff_difference_memH01 hΩ hΩb
    (logBoundaryDatum_contDiff ξ hd 1) (logBoundaryDatum_contDiff ξ he 1) hcb (by
      intro x hx
      have hnorm : max d e/2 < ‖x-ξ‖ := by
        simpa only [Set.mem_compl_iff,Metric.mem_closedBall,dist_eq_norm,not_le] using hx
      have hdout : d/2 ≤ ‖x-ξ‖ := by linarith [le_max_left d e]
      have heout : e/2 ≤ ‖x-ξ‖ := by linarith [le_max_right d e]
      simp only [logBoundaryDatum,exteriorCutoff_eq_one hd hdout,
        exteriorCutoff_eq_one he heout,one_mul])
  exact weak_replacement_change_datum hΩ hΩb
    (contDiff_one_memW1p_two hΩ hΩb (logBoundaryDatum_contDiff ξ he 1))
    hH hK hHd hKe hdata

end RadialPower.ProjectionWeak

#print axioms RadialPower.ProjectionWeak.contDiff_difference_memH01
#print axioms RadialPower.ProjectionWeak.weak_logarithmic_radius_independent
