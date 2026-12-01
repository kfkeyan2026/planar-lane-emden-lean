import Mathlib

set_option autoImplicit false
noncomputable section
namespace RadialPower.Residual

/-- The actual additive profile perturbation after dividing the physical
projection error by its nonzero amplitude prefactor. -/
def normalizedPerturbation (p B E rem : ℝ) : ℝ := E+(p/B)*rem

theorem normalized_local_formula {p B v E rem total : ℝ}
    (hp : p≠0) (hB : B≠0)
    (h : total=(B/p)*(p+v)+(B/p)*E+rem) :
    total=(B/p)*(p+v+normalizedPerturbation p B E rem) := by
  rw [h]
  dsimp [normalizedPerturbation]
  field_simp
  ring

/-- A genuine positive lower amplitude bound controls the normalized
projection remainder; no normalized-error estimate is assumed. -/
theorem normalized_perturbation_bound {p B b₀ E rem Cg Cr d e : ℝ}
    (hp : 0<p) (hb₀ : 0<b₀) (hB : b₀≤B)
    (hCg : 0≤Cg) (hCr : 0≤Cr) (hd : 0≤d) (he : 0≤e)
    (hE : |E|≤Cg*d) (hrem : |rem|≤Cr*e/p) :
    |normalizedPerturbation p B E rem|≤(Cg+Cr/b₀+1)*(d+e) := by
  have hBp : 0<B := hb₀.trans_le hB
  have hr : |(p/B)*rem|≤(Cr/b₀)*e := by
    rw [abs_mul,abs_of_pos (div_pos hp hBp)]
    calc
      _ ≤ (p/B)*(Cr*e/p) := mul_le_mul_of_nonneg_left hrem (div_pos hp hBp).le
      _ = (Cr*e)/B := by field_simp
      _ ≤ (Cr*e)/b₀ := div_le_div_of_nonneg_left (mul_nonneg hCr he) hb₀ hB
      _ = (Cr/b₀)*e := by ring
  have h := (abs_add_le E ((p/B)*rem)).trans (add_le_add hE hr)
  change |normalizedPerturbation p B E rem|≤Cg*d+(Cr/b₀)*e at h
  have hratio : 0≤Cr/b₀ := div_nonneg hCr hb₀.le
  exact h.trans (by nlinarith [mul_nonneg hCg he,mul_nonneg hratio hd])

end RadialPower.Residual
