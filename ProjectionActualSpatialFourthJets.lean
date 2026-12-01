import ProjectionLogFourthJets
import ProjectionScalarRescaling
import ProjectionSpatialFiniteComposition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionSpatial
open ProjectionTail

/-- Genuine physical-space remainder jets through order four, uniformly
on every translated compact annulus and the original parameter rectangle.
The scale is any positive delta at most the fixed inner radius. -/
theorem uniform_actual_spatial_remainder_four_jets {k₀ k₁ m l u d R : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hm : 2 < m) (hd : 0 < d) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u →
      2 < p ∧ 2 < κ*p ∧ -(κ*p) < s ∧ ∀ a : PowerSolution p (κ*p) s,
      ∀ δ : ℝ, 0 < δ → δ ≤ d → ∀ ξ x : Plane,
      d ≤ ‖x-ξ‖ → ‖x-ξ‖ ≤ R →
      ContDiffAt ℝ 4 (fun y : Plane => logTailRemainder a.u (massA a) (tailC a) (‖y-ξ‖/δ)) x ∧
      ContDiffAt ℝ 4 (fun y : Plane => logTailRemainder a.v (massB a) (tailD a) (‖y-ξ‖/δ)) x ∧
      ∀ n ≤ 4,
      ‖iteratedFDeriv ℝ n (fun y : Plane => logTailRemainder a.u (massA a) (tailC a) (‖y-ξ‖/δ)) x‖+
      ‖iteratedFDeriv ℝ n (fun y : Plane => logTailRemainder a.v (massB a) (tailD a) (‖y-ξ‖/δ)) x‖ ≤
        C*δ^(m-2) := by
  obtain ⟨P,D,hP,hD,ht⟩ := uniform_actual_log_remainder_four_jets hJ hk₀ hm
  obtain ⟨B,hB,hcomp⟩ := radial_composition_finite_jets (R := R) hd hm 4
  refine ⟨P,2*B*D,hP,by positivity,?_⟩
  intro p κ s hp hκ hs
  obtain ⟨hp1,hq1,hstart,hactual⟩ := ht p κ s hp hκ hs
  refine ⟨hp1,hq1,hstart,?_⟩
  intro a δ hδ hδd ξ x hdx hxR
  have hA : 0 ≤ D*δ^(m-2) := mul_nonneg hD.le (Real.rpow_nonneg hδ.le _)
  have hu : ∀ r : ℝ, d ≤ r → r ≤ R →
      ContDiffAt ℝ 4 (fun t => logTailRemainder a.u (massA a) (tailC a) (t/δ)) r ∧
      ∀ n ≤ 4, |iteratedDeriv n (fun t => logTailRemainder a.u (massA a) (tailC a) (t/δ)) r| ≤
        (D*δ^(m-2))*r^(2-m-(n:ℝ)) := by
    intro r hr _hrR
    have hrd : 1 ≤ r/δ := (le_div_iff₀ hδ).mpr (by linarith)
    obtain ⟨hsmooth,_hv,hjets⟩ := hactual a (r/δ) hrd
    exact local_scalar_rescaling 4 hδ (hd.trans_le hr) hsmooth
      (fun n hn => (le_add_of_nonneg_right (abs_nonneg _)).trans (hjets n hn))
  have hv : ∀ r : ℝ, d ≤ r → r ≤ R →
      ContDiffAt ℝ 4 (fun t => logTailRemainder a.v (massB a) (tailD a) (t/δ)) r ∧
      ∀ n ≤ 4, |iteratedDeriv n (fun t => logTailRemainder a.v (massB a) (tailD a) (t/δ)) r| ≤
        (D*δ^(m-2))*r^(2-m-(n:ℝ)) := by
    intro r hr _hrR
    have hrd : 1 ≤ r/δ := (le_div_iff₀ hδ).mpr (by linarith)
    obtain ⟨_hu,hsmooth,hjets⟩ := hactual a (r/δ) hrd
    exact local_scalar_rescaling 4 hδ (hd.trans_le hr) hsmooth
      (fun n hn => (le_add_of_nonneg_left (abs_nonneg _)).trans (hjets n hn))
  obtain ⟨huC,huJ⟩ := hcomp _ _ hA hu ξ x hdx hxR
  obtain ⟨hvC,hvJ⟩ := hcomp _ _ hA hv ξ x hdx hxR
  refine ⟨huC,hvC,?_⟩
  intro n hn
  have hh := add_le_add (huJ n hn) (hvJ n hn)
  nlinarith

end RadialPower.ProjectionSpatial

#print axioms RadialPower.ProjectionSpatial.uniform_actual_spatial_remainder_four_jets
