import FinitePowerLocalSources
import RadialUniformFlux

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower

/-- Uniform transfer of a strict entire-mass margin to actual finite-power
fluxes. This is the radius needed for whole-half-line decay. -/
theorem finite_power_uniform_supercritical_flux (family : ∀ s, RadialShooting.Solution s)
    {l u m : ℝ} (hl : FiniteMass (family l)) (hu : FiniteMass (family u))
    (hA : m < shootingMassA family u) (hB : m < shootingMassB family l) :
    ∃ R δ : ℝ, 1 ≤ R ∧ 0 < δ ∧ ∀ p q s : ℝ,
      0 < p → 0 < q → 1/p ≤ δ → 1/q ≤ δ → s ∈ Icc l u →
      ∀ a : PowerSolution p q s, m < -R*a.du R ∧ m < -R*a.dv R := by
  let m₁ := (m+min (shootingMassA family u) (shootingMassB family l))/2
  have hmin : m < min (shootingMassA family u) (shootingMassB family l) := lt_min hA hB
  have hmm : m < m₁ := by dsimp [m₁]; linarith
  have hmA : m₁ < shootingMassA family u := by
    dsimp [m₁]; linarith [min_le_left (shootingMassA family u) (shootingMassB family l)]
  have hmB : m₁ < shootingMassB family l := by
    dsimp [m₁]; linarith [min_le_right (shootingMassA family u) (shootingMassB family l)]
  obtain ⟨R,hR,hflux⟩ := exists_uniform_entire_flux family hl hu hmA hmB
  let S := |l|+|u|
  have hS : 0 ≤ S := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  obtain ⟨δ₀,K,hδ₀,hK,hclose⟩ := finite_power_local_flux_bound S R hS hR0
  let δ := min δ₀ ((m₁-m)/(4*K))
  have hδ : 0 < δ := lt_min hδ₀ (div_pos (sub_pos.mpr hmm) (by positivity))
  have hδ₁ : δ ≤ δ₀ := min_le_left _ _
  have hδ₂ : δ*(4*K) ≤ m₁-m :=
    (le_div_iff₀ (by positivity : (0:ℝ)<4*K)).mp (min_le_right _ _)
  refine ⟨R,δ,hR,hδ,?_⟩
  intro p q s hp hq hpd hqd hs a
  have hsS : |s| ≤ S := by
    apply abs_le.mpr
    dsimp [S]
    constructor <;> linarith [hs.1,hs.2,neg_abs_le l,le_abs_self u,abs_nonneg l,abs_nonneg u]
  have hc := hclose p q s hp hq (hpd.trans hδ₁) (hqd.trans hδ₁) hsS a (family s)
    R ⟨hR0,le_rfl⟩
  have hf := hflux s hs
  have hsmall : K*(1/p+1/q) ≤ (m₁-m)/2 := by
    have hh := mul_le_mul_of_nonneg_left (add_le_add hpd hqd) hK.le
    nlinarith
  constructor
  · have hh := (abs_le.mp hc.1).1
    linarith [hf.1]
  · have hh := (abs_le.mp hc.2).1
    linarith [hf.2]

end RadialPower

#print axioms RadialPower.finite_power_uniform_supercritical_flux
