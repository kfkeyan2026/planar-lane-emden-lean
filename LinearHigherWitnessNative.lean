import LinearHigherWitnessFromSobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace RadialPower.ProjectedLinear
open DifferentialGeometry.Analysis.Sobolev.Euclidean
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Native iterated Sobolev membership controls the actual weak gradient
of any specified witness; no agreement with its chosen derivative is assumed. -/
theorem memWkp_two_gradient_memW1p {u : E → ℝ} {Ω : Set E} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hΩ : IsOpen Ω)
    (hu : MemWkp 2 p u Ω) (w : DeGiorgi.MemW1pWitness q u Ω) (i : Fin 2) :
    DeGiorgi.MemW1p p (fun x => w.weakGrad x i) Ω := by
  have he : chosenWeakPartialOrZero p i u Ω =ᵐ[volume.restrict Ω]
      (fun x => w.weakGrad x i) :=
    (chosenWeakPartialOrZero_isWeakPartial_of_mem hu.memW1p i).ae_eq hΩ (w.isWeakGrad i)
      ((chosenWeakPartialOrZero_memLp_of_mem hu.memW1p i).locallyIntegrable hp)
      ((w.weakGrad_component_memLp i).locallyIntegrable hq)
  exact (MemW1p_congr_ae hΩ he).mp (MemWkp.one_iff_memW1p.mp (hu.chosenWeakPartial_mem i))

theorem memWkp_two_exists_second_witness {u : E → ℝ} {Ω : Set E} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hΩ : IsOpen Ω) (hu : MemWkp 2 p u Ω) :
    ∃ w : DeGiorgi.MemW1pWitness p u Ω,
      ∀ i : Fin 2,DeGiorgi.MemW1p p (fun x => w.weakGrad x i) Ω :=
  ⟨hu.memW1p.someWitness,fun i => memWkp_two_gradient_memW1p hp hp hΩ hu _ i⟩

theorem secondWitnessAtExponent_of_native {u : E → ℝ} {Ω : Set E} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hΩ : IsOpen Ω) (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (h2 : ∀ i : Fin 2,DeGiorgi.MemW1p 2 (fun x => w.weakGrad x i) Ω)
    (hu : MemWkp 2 p u Ω) : SecondWitnessAtExponent p w :=
  secondWitnessAtExponent_of_second_weak hp hΩ w h2 hu.memW1p
    (fun i => memWkp_two_gradient_memW1p hp (by norm_num) hΩ hu w i)

end RadialPower.ProjectedLinear
