import LinearHigherWitnessRestriction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- True higher Sobolev membership controls the specified H2 weak field,
by distributional uniqueness rather than by choosing unrelated derivatives. -/
theorem witnessAtExponent_of_memW1p {u : E → ℝ} {Ω : Set E} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hΩ : IsOpen Ω) (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (hu : DeGiorgi.MemW1p p u Ω) : WitnessAtExponent p w := by
  let v := hu.someWitness
  refine ⟨hu.1,?_⟩
  intro i
  exact (v.weakGrad_component_memLp i).ae_eq ((v.isWeakGrad i).ae_eq hΩ
    (w.isWeakGrad i) ((v.weakGrad_component_memLp i).locallyIntegrable hp)
    ((w.weakGrad_component_memLp i).locallyIntegrable (by norm_num)))

theorem secondWitnessAtExponent_of_second_weak {u : E → ℝ} {Ω : Set E} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hΩ : IsOpen Ω) (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (h2 : ∀ i : Fin 2, DeGiorgi.MemW1p 2 (fun x => w.weakGrad x i) Ω)
    (hu : DeGiorgi.MemW1p p u Ω)
    (hg : ∀ i : Fin 2, DeGiorgi.MemW1p p (fun x => w.weakGrad x i) Ω) :
    SecondWitnessAtExponent p w :=
  ⟨witnessAtExponent_of_memW1p hp hΩ w hu,fun i =>
    ⟨(h2 i).someWitness,witnessAtExponent_of_memW1p hp hΩ (h2 i).someWitness (hg i)⟩⟩

end RadialPower.ProjectedLinear
