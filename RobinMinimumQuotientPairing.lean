import GreenQuotientInfimum
import LeastEnergyLpPairing

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PlanarPDE.RobinMinimum
open GreenQuotient

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem quotient_mul_image_norm_le (T : X →L[ℝ] Y) (f : X) :
    normQuotientInf T*‖T f‖ ≤ ‖f‖ := by
  by_cases hf : f=0
  · simp [hf]
  by_cases ht : T f=0
  · simp [ht]
  exact (le_div_iff₀ (norm_pos_iff.mpr ht)).mp (normQuotientInf_le_trial T hf)

theorem quotient_mul_pairing_le (T : X →L[ℝ] Y)
    (B : Y →L[ℝ] Z →L[ℝ] ℝ)
    (hB : ∀y z,|B y z| ≤ ‖y‖*‖z‖)
    (hS : 0 ≤ normQuotientInf T) (f : X) (g : Z) :
    normQuotientInf T*B (T f) g ≤ ‖f‖*‖g‖ := by
  have hb := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB (T f) g)) hS
  have ht := mul_le_mul_of_nonneg_right (quotient_mul_image_norm_le T f) (norm_nonneg g)
  calc
    normQuotientInf T*B (T f) g ≤ normQuotientInf T*(‖T f‖*‖g‖) := hb
    _ = (normQuotientInf T*‖T f‖)*‖g‖ := by ring
    _ ≤ ‖f‖*‖g‖ := ht

/-- An attained quotient identity implies comparison with every pair of
the same norms. Maximality is derived, not added as a hypothesis. -/
theorem pairing_maximality_of_quotient_identity (T : X →L[ℝ] Y)
    (B : Y →L[ℝ] Z →L[ℝ] ℝ)
    (hB : ∀y z,|B y z| ≤ ‖y‖*‖z‖)
    (hS : 0 < normQuotientInf T) {f₀ f : X} {g₀ g : Z}
    (he : normQuotientInf T*B (T f₀) g₀ = ‖f₀‖*‖g₀‖)
    (hf : ‖f‖ = ‖f₀‖) (hg : ‖g‖ = ‖g₀‖) :
    B (T f) g ≤ B (T f₀) g₀ := by
  apply (mul_le_mul_iff_right₀ hS).mp
  have hh := quotient_mul_pairing_le T B hB hS.le f g
  simpa only [hf,hg,←he] using hh

end PlanarPDE.RobinMinimum
