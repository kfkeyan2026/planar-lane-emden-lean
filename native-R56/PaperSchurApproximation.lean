import Mathlib

set_option linter.deprecated false
open scoped InnerProductSpace Topology
open Filter

namespace PlanarArxiv.SchurApproximation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

local notation "B" => H →L[ℝ] H

/-- Ring inversion is continuous at an invertible operator. -/
private theorem continuousAt_operatorInverse (u : Bˣ) :
    ContinuousAt (Ring.inverse : B → B) (u : B) := by
  have hu : IsUnit (u : B) := u.isUnit
  exact?

/-- Operator-norm convergence of the blocks implies operator-norm convergence
of the full Schur expression. Invertibility of the limiting denominator is
expressed by a unit in the algebra of bounded operators. -/
theorem tendsto_schur
    (Cₙ Dₙ : ℕ → B) (C D : B)
    (hC : Tendsto Cₙ atTop (𝓝 C))
    (hD : Tendsto Dₙ atTop (𝓝 D))
    (u : Bˣ) (hu : (u : B) = 1 + C) :
    Tendsto
      (fun n => 1 - Cₙ n + Dₙ n * Ring.inverse (1 + Cₙ n) * Dₙ n)
      atTop
      (𝓝 (1 - C + D * Ring.inverse (1 + C) * D)) := by
  have hI : Tendsto (fun _ : ℕ => (1 : B)) atTop (𝓝 1) :=
    tendsto_const_nhds
  have hden : Tendsto (fun n => 1 + Cₙ n) atTop (𝓝 (1 + C)) :=
    hI.add hC
  have hinv_cont : ContinuousAt (Ring.inverse : B → B) (1 + C) :=
    hu ▸ continuousAt_operatorInverse u
  have hinv :
      Tendsto (fun n => Ring.inverse (1 + Cₙ n)) atTop
        (𝓝 (Ring.inverse (1 + C))) :=
    hinv_cont.tendsto.comp hden
  exact (hI.sub hC).add ((hD.mul hinv).mul hD)

end PlanarArxiv.SchurApproximation
