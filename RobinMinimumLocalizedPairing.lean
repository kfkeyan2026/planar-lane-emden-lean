import GreenQuotientOperator
import SignedGreenLocalizedClassical

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace PlanarPDE.RobinMinimum
open GreenQuotient RadialPower.SignedGreen RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem continuous_cutoff_mul_memLp {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (χ : E→ℝ) (hχ : Continuous χ)
    {f : E→ℝ} (hf : MemLp f ∞ (volume.restrict Ω)) :
    MemLp (fun x=>χ x*f x) ∞ (volume.restrict Ω) := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨B,hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hχ.continuousOn
  apply MemLp.of_bound (hχ.aestronglyMeasurable.restrict.mul hf.aestronglyMeasurable)
    (max B 0*(eLpNorm f ∞ (volume.restrict Ω)).toReal)
  filter_upwards [memLp_top_ae_abs_bound hf,ae_restrict_mem hΩ.measurableSet] with x hfx hx
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
  have hχx : |χ x| ≤ max B 0 := by
    exact (hB x (subset_closure hx)).trans (le_max_left _ _)
  exact mul_le_mul hχx hfx (abs_nonneg _) (le_max_right _ _)

/-- The actual bounded-data Dirichlet solution of a localized source is
the canonical Green integral at every point of the original closure. -/
theorem bounded_dirichlet_localized_representation {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (χ : E→ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ⊆Ω)
    {f : E→ℝ} (hf : MemLp f ∞ (volume.restrict Ω))
    (hχf : MemLp (fun x=>χ x*f x) ∞ (volume.restrict Ω)) :
    EqOn (boundedDirichletRep hΩ hb hg (fun x=>χ x*f x) hχf)
      (fun x=>∫y in Ω,canonicalGreen hΩ hb hg (x,y)*(χ y*f y)) (closure Ω) := by
  have hP := boundedDirichletRep_spec hΩ hb hg (fun x=>χ x*f x) hχf
  have he := continuous_solution_eq_localized_canonicalGreen hΩ hb hg χ hχ hc hs
    hf.aestronglyMeasurable ENNReal.toReal_nonneg (memLp_top_ae_abs_bound hf)
    hP.2.1 hP.1.continuousOn
  intro x hx
  rw [he hx]
  apply integral_congr_ae
  filter_upwards [] with y
  ring

/-- A literal two-variable Green pairing for the same genuine Dirichlet
operator. This is an iterated integral identity, without invoking Fubini. -/
theorem bounded_dirichlet_localized_pairing {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (χ : E→ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ⊆Ω)
    {f : E→ℝ} (hf : MemLp f ∞ (volume.restrict Ω))
    (hχf : MemLp (fun x=>χ x*f x) ∞ (volume.restrict Ω)) (g : E→ℝ) :
    (∫x in Ω,boundedDirichletRep hΩ hb hg (fun y=>χ y*f y) hχf x*g x) =
      ∫x in Ω,∫y in Ω,canonicalGreen hΩ hb hg (x,y)*(χ y*f y)*g x := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  rw [bounded_dirichlet_localized_representation hΩ hb hg χ hχ hc hs hf hχf
    (subset_closure hx)]
  exact (integral_mul_const (g x) _).symm

theorem bounded_dirichlet_double_cutoff_pairing {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (χ : E→ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ⊆Ω)
    {f : E→ℝ} (hf : MemLp f ∞ (volume.restrict Ω))
    (hχf : MemLp (fun x=>χ x*f x) ∞ (volume.restrict Ω)) (g : E→ℝ) :
    (∫x in Ω,boundedDirichletRep hΩ hb hg (fun y=>χ y*f y) hχf x*(χ x*g x)) =
      ∫x in Ω,∫y in Ω,canonicalGreen hΩ hb hg (x,y)*(χ y*f y)*(χ x*g x) :=
  bounded_dirichlet_localized_pairing hΩ hb hg χ hχ hc hs hf hχf (fun x=>χ x*g x)

end PlanarPDE.RobinMinimum
