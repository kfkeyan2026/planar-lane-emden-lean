import ProjectionWeakSobolev

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section

namespace RadialPower.ProjectionWeak

/-- Change the datum only on a null set, retaining the same actual weak gradient. -/
def witnessCongrAE {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw : DeGiorgi.MemW1pWitness 2 f Ω)
    (he : f =ᵐ[volume.restrict Ω] g) : DeGiorgi.MemW1pWitness 2 g Ω where
  memLp := hw.memLp.ae_eq he
  weakGrad := hw.weakGrad
  weakGrad_component_memLp := hw.weakGrad_component_memLp
  isWeakGrad := by
    intro i φ hφ hc hs
    calc
      (∫ x in Ω, g x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
          ∫ x in Ω, f x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
        apply integral_congr_ae
        filter_upwards [he] with x hx
        rw [hx]
      _ = -∫ x in Ω, hw.weakGrad x i * φ x := hw.isWeakGrad i φ hφ hc hs

end RadialPower.ProjectionWeak
