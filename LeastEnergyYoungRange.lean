import GreenQuotientBoundedNorm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace PlanarPDE.GreenQuotient
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Every finite pair 1<r<s lies in a strict logarithmic Young range. -/
theorem strict_young_exponent {r s : ℝ} (hr : 1 < r) (hrs : r < s) :
    let h := 1/(1+1/s-1/r)
    0 < h ∧ h < s ∧ 1+1/s = 1/r+1/h := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hs0 : 0 < s := hr0.trans hrs
  have hir : 1/r < 1 := (div_lt_one hr0).mpr hr
  have hsigma : 0 < 1+1/s-1/r := by linarith [one_div_pos.mpr hs0]
  have hi : 1/s < 1+1/s-1/r := by linarith
  have hh := one_div_lt_one_div_of_lt (one_div_pos.mpr hs0) hi
  simp only [one_div_one_div] at hh
  exact ⟨one_div_pos.mpr hsigma,hh,by rw [one_div_one_div]; ring⟩

/-- The actual bounded-source estimate is available in every strict source
range needed for the truncation compactness proof. -/
theorem boundedGreenToLp_has_norm_bound {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] {D r s : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal s)]
    (hD : 0 < D) (hr : 1 < r) (hrs : r < s)
    (hdiam : ∀x∈closure Ω, ∀y∈Ω, ‖x-y‖ < D) :
    ∃C : ℝ, ∀f : Lp ℝ ∞ (volume.restrict Ω),
      ‖boundedGreenToLp hΩ hb hg (ENNReal.ofReal s) f‖ ≤
        C*‖linftyInclusion (volume.restrict Ω) (ENNReal.ofReal r) f‖ := by
  obtain ⟨hh,hhs,he⟩ := strict_young_exponent hr hrs
  exact ⟨_,boundedGreenToLp_sharp_norm_bound hΩ hb hg hD
    (zero_lt_one.trans hr) hh (hr.trans hrs) hrs hhs he hdiam⟩

end PlanarPDE.GreenQuotient
