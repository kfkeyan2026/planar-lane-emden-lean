import ResidualActualPotentialIntegral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set MeasureTheory
namespace RadialPower.ProjectedLinear
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Cutoff testing preserves the true core L1 estimate on an arbitrary
original domain. No integrability outside the core is needed. -/
theorem cutoff_core_integral_bound {S Ω : Set Plane} (hS : MeasurableSet S)
    {F χ : Plane→ℝ} (hF : IntegrableOn F S) (hF0 : ∀x∈S,0≤F x)
    (hχ : Continuous χ) {B : ℝ} (hB : ∀x,|χ x|≤B)
    (hzero : ∀x,x∉S→χ x=0) :
    IntegrableOn (fun x => |χ x| *F x) Ω ∧
      (∫x in Ω,|χ x| *F x) ≤ B*(∫x in S,F x) := by
  have hi : Integrable (S.indicator F) := (integrable_indicator_iff hS).mpr hF
  have hbi : Integrable (fun x=>|χ x| *S.indicator F x) := hi.bdd_mul
    hχ.abs.aestronglyMeasurable (Filter.Eventually.of_forall (fun x=>by simpa using hB x))
  have he : (fun x=>|χ x| *S.indicator F x)=(fun x=>|χ x| *F x) := by
    funext x
    by_cases hx:x∈S
    · simp [hx]
    · simp [hx,hzero x hx]
  rw [he] at hbi
  have hnon (x : Plane) : 0≤|χ x| *F x := by
    by_cases hx:x∈S
    · exact mul_nonneg (abs_nonneg _) (hF0 x hx)
    · simp [hzero x hx]
  refine ⟨hbi.integrableOn,?_⟩
  calc
    _ ≤ ∫x,|χ x| *F x := setIntegral_le_integral hbi (Filter.Eventually.of_forall hnon)
    _ ≤ ∫x,B*S.indicator F x := integral_mono hbi (hi.const_mul B) (fun x=>by
      by_cases hx:x∈S
      · simpa only [Set.indicator_of_mem hx] using mul_le_mul_of_nonneg_right (hB x) (hF0 x hx)
      · simp [hx,hzero x hx])
    _ = B*(∫x in S,F x) := by rw [integral_const_mul,integral_indicator hS]

end RadialPower.ProjectedLinear
#print axioms RadialPower.ProjectedLinear.cutoff_core_integral_bound
