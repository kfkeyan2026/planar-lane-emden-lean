import SignedGreenLocalizedKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.SignedGreen
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The original domain's Lebesgue measure, represented on its closure.
No boundary mass is added. -/
def closedDomainMeasure (Ω : Set Plane) : Measure (closure Ω) :=
  Measure.comap Subtype.val (volume.restrict Ω)

theorem closedDomain_integral (Ω : Set Plane) (g : Plane → ℝ) :
    (∫ y : closure Ω, g y ∂closedDomainMeasure Ω) = ∫ y in Ω, g y := by
  rw [closedDomainMeasure,integral_subtype_comap isClosed_closure.measurableSet]
  rw [Measure.restrict_restrict isClosed_closure.measurableSet,
    inter_eq_right.mpr subset_closure]

theorem closedDomain_integrable_iff (Ω : Set Plane) (g : Plane → ℝ) :
    Integrable (fun y : closure Ω => g y) (closedDomainMeasure Ω) ↔
      IntegrableOn g Ω := by
  change Integrable (g ∘ Subtype.val) ((volume.restrict Ω).comap Subtype.val) ↔ _
  rw [← integrableOn_iff_comap_subtypeVal isClosed_closure.measurableSet]
  rw [IntegrableOn,Measure.restrict_restrict isClosed_closure.measurableSet,
    inter_eq_right.mpr subset_closure]
  rfl

/-- Every continuous closure test has an ambient representative continuous
on that closure; no ambient continuity or extra Tietze hypothesis is needed. -/
theorem closedDomain_weak_tests {Ω : Set Plane} (f : ℕ → Plane → ℝ)
    (hweak : ∀ ψ : Plane → ℝ, ContinuousOn ψ (closure Ω) →
      Tendsto (fun n => ∫ y in Ω, ψ y * f n y) atTop (𝓝 0)) :
    ∀ ψ : C(closure Ω,ℝ), Tendsto
      (fun n => ∫ y : closure Ω, ψ y * f n y ∂closedDomainMeasure Ω) atTop (𝓝 0) := by
  classical
  intro ψ
  let g : Plane → ℝ := fun y => if h : y ∈ closure Ω then ψ ⟨y,h⟩ else 0
  have hg (y : closure Ω) : g y = ψ y := by simp [g,y.property]
  have hc : ContinuousOn g (closure Ω) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert ψ.continuous using 1
    ext y
    exact hg y
  have heq (n : ℕ) :
      (∫ y : closure Ω, ψ y * f n y ∂closedDomainMeasure Ω) =
      ∫ y in Ω, g y * f n y := by
    rw [← closedDomain_integral Ω (fun y => g y*f n y)]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change ψ y * f n y = g y * f n y
      rw [hg]
  simpa only [heq] using hweak g hc

end RadialPower.SignedGreen
