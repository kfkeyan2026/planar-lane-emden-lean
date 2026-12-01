import DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolev
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace RadialPower.ProjectedLinear

open DifferentialGeometry.Analysis.Sobolev.Euclidean

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem second_weak_derivatives_lower_exponent
    {Ω : Set E} (hΩ : IsOpen Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {u : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (hsecond : ∀ i : Fin 2,
      DeGiorgi.MemW1p 2 (fun x => w.weakGrad x i) Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    MemWkp 2 p u Ω := by
  let wp : DeGiorgi.MemW1pWitness p u Ω :=
    { memLp := w.memLp.mono_exponent hp2
      weakGrad := w.weakGrad
      weakGrad_component_memLp := fun i =>
        (w.weakGrad_component_memLp i).mono_exponent hp2
      isWeakGrad := w.isWeakGrad }
  apply MemWkp.of_weakGrad_memWkp (k := 1) hp hΩ wp
  intro i
  apply MemWkp.one_iff_memW1p.mpr
  change DeGiorgi.MemW1p p (fun x => w.weakGrad x i) Ω
  rcases hsecond i with ⟨hi_memLp, hi_deriv⟩
  refine ⟨hi_memLp.mono_exponent hp2, ?_⟩
  intro j
  rcases hi_deriv j with ⟨g, hg_memLp, hg_weak⟩
  exact ⟨g, hg_memLp.mono_exponent hp2, hg_weak⟩

end RadialPower.ProjectedLinear
