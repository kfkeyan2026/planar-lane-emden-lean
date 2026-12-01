import ProjectionReflectionWeakDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine reflection of an arbitrary half-plane Sobolev witness. There
is no zero-trace or smoothness hypothesis on the datum. -/
def evenReflectionWitness {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ}
    (w : DeGiorgi.MemW1pWitness p f UpperHalfPlane) :
    DeGiorgi.MemW1pWitness p (evenExtension f) univ where
  memLp := by simpa only [Measure.restrict_univ] using evenExtension_memLp w.memLp
  weakGrad := fun x => WithLp.toLp 2
    ![evenExtension (fun y => w.weakGrad y 0) x,oddExtension (fun y => w.weakGrad y 1) x]
  weakGrad_component_memLp := by
    intro i
    fin_cases i
    · change MemLp (evenExtension (fun y => w.weakGrad y 0)) p (volume.restrict univ)
      rw [Measure.restrict_univ]
      exact evenExtension_memLp (w.weakGrad_component_memLp 0)
    · change MemLp (oddExtension (fun y => w.weakGrad y 1)) p (volume.restrict univ)
      rw [Measure.restrict_univ]
      exact oddExtension_memLp (w.weakGrad_component_memLp 1)
  isWeakGrad := by
    intro i
    fin_cases i
    · exact evenExtension_weak_tangential (w.memLp.locallyIntegrable hp)
        ((w.weakGrad_component_memLp 0).locallyIntegrable hp) (w.isWeakGrad 0)
    · exact evenExtension_weak_normal (w.memLp.locallyIntegrable hp)
        ((w.weakGrad_component_memLp 1).locallyIntegrable hp) (w.isWeakGrad 1)

@[simp] theorem evenReflectionWitness_gradient_zero {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ}
    (w : DeGiorgi.MemW1pWitness p f UpperHalfPlane) (x : E) :
    (evenReflectionWitness hp w).weakGrad x 0 = evenExtension (fun y => w.weakGrad y 0) x := rfl

@[simp] theorem evenReflectionWitness_gradient_one {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ}
    (w : DeGiorgi.MemW1pWitness p f UpperHalfPlane) (x : E) :
    (evenReflectionWitness hp w).weakGrad x 1 = oddExtension (fun y => w.weakGrad y 1) x := rfl

theorem evenReflectionWitness_eLpNorm_bounds {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ}
    (w : DeGiorgi.MemW1pWitness p f UpperHalfPlane) :
    eLpNorm (evenExtension f) p volume ≤ 2*eLpNorm f p (volume.restrict UpperHalfPlane) ∧
      ∀ i : Fin 2, eLpNorm (fun x => (evenReflectionWitness hp w).weakGrad x i) p volume ≤
        2*eLpNorm (fun x => w.weakGrad x i) p (volume.restrict UpperHalfPlane) := by
  refine ⟨evenExtension_eLpNorm_le hp w.memLp,?_⟩
  intro i
  fin_cases i
  · change eLpNorm (evenExtension (fun x => w.weakGrad x 0)) p volume ≤
      2*eLpNorm (fun x => w.weakGrad x 0) p (volume.restrict UpperHalfPlane)
    exact evenExtension_eLpNorm_le hp (w.weakGrad_component_memLp 0)
  · change eLpNorm (oddExtension (fun x => w.weakGrad x 1)) p volume ≤
      2*eLpNorm (fun x => w.weakGrad x 1) p (volume.restrict UpperHalfPlane)
    exact oddExtension_eLpNorm_le hp (w.weakGrad_component_memLp 1)

theorem halfPlane_evenExtension_memW1p {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ}
    (hf : DeGiorgi.MemW1p p f UpperHalfPlane) :
    DeGiorgi.MemW1p p (evenExtension f) univ := (evenReflectionWitness hp hf.someWitness).memW1p

theorem evenExtension_eqOn_upper (f : E → ℝ) : EqOn (evenExtension f) f UpperHalfPlane := by
  intro x hx
  exact congrArg f (foldNormal_eq_self (show 0 ≤ x 1 from le_of_lt hx))

end RadialPower.ProjectionBoundaryRegularity
