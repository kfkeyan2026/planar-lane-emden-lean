import NonlinearNormalizedTaylor
import ResidualPhysicalPower

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

namespace RadialPower.Residual

open ProjectionCell

def physicalNonlinearRemainder (p b h : ℝ) : ℝ :=
  (max (b + h) 0)^p - (max b 0)^p - p * (max b 0)^(p - 1) * h

theorem scaled_cell_nonlinear_remainder {p B : ℝ}
    (hp : 1 < p) (hB : 0 < B) (z h : ℝ) :
    physicalNonlinearRemainder p ((B / p) * (p + z)) h =
      B^p * scalarNonlinearRemainder (powerSource p) z (p * h / B) := by
  have hp0 : 0 < p := by linarith
  have hshift :
      (B / p) * (p + z) + h =
        (B / p) * (p + (z + p * h / B)) := by
    field_simp [hp0.ne', hB.ne']
    ring
  unfold physicalNonlinearRemainder
  rw [hshift, scaled_cell_power hp0 hB,
    scaled_cell_power hp0 hB, scaled_cell_potential hp hB]
  unfold scalarNonlinearRemainder
  field_simp [hB.ne']

theorem actual_physical_nonlinear_factors {p q : ℝ}
    (hp : 1 < p) (hq : 1 < q) (L z w hV hU : ℝ) :
    let A := amplitudeU p q L
    let B := amplitudeV p q L
    let δ := Real.exp (-L)
    δ^2 * physicalNonlinearRemainder p ((B / p) * (p + z)) hV =
      (A / q) * scalarNonlinearRemainder (powerSource p) z (p * hV / B) ∧
    δ^2 * physicalNonlinearRemainder q ((A / q) * (q + w)) hU =
      (B / p) * scalarNonlinearRemainder (powerSource q) w (q * hU / A) := by
  dsimp only
  obtain ⟨hA, hB, hbalU, hbalV⟩ := actual_amplitude_balances hp hq L
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hfactorU :
      (Real.exp (-L))^2 * (amplitudeV p q L)^p =
        amplitudeU p q L / q := by
    apply (eq_div_iff hq0.ne').mpr
    have hh := (div_eq_iff hA.ne').mp hbalU
    nlinarith [hh]
  have hfactorV :
      (Real.exp (-L))^2 * (amplitudeU p q L)^q =
        amplitudeV p q L / p := by
    apply (eq_div_iff hp0.ne').mpr
    have hh := (div_eq_iff hB.ne').mp hbalV
    nlinarith [hh]
  constructor
  · rw [scaled_cell_nonlinear_remainder hp hB, ← mul_assoc, hfactorU]
  · rw [scaled_cell_nonlinear_remainder hq hA, ← mul_assoc, hfactorV]

end RadialPower.Residual
