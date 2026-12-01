import FiniteTailLogAbsorption
import FinitePowerLogGrowth
import PowerParameterComplete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- All genuine mixed reciprocal/source-argument jets, at actual finite
profiles, have a common pointwise power envelope, even after any prescribed
logarithmic weight. No source-decay or profile-growth hypothesis is assumed. -/
theorem finite_power_uniform_mixed_source_jets
    (family : ∀ s, RadialShooting.Solution s) (N j : ℕ)
    {l u m : ℝ} (hl : FiniteMass (family l)) (hu : FiniteMass (family u))
    (hm : 2 < m) (hA : m < shootingMassA family u)
    (hB : m < shootingMassB family l) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ (N:ℝ)*δ < 1 ∧
      ∀ p q s : ℝ, 0 < p → 0 < q → 1/p ≤ δ → 1/q ≤ δ →
      s ∈ Icc l u → ∀ a : PowerSolution p q s, ∀ n ≤ N, ∀ r ≥ 1,
      (‖iteratedFDerivWithin ℝ n
        (fun z : ℝ×ℝ => parameterPower z.1 z.2) {z | 0 ≤ z.1} (1/p,a.v r)‖+
       ‖iteratedFDerivWithin ℝ n
        (fun z : ℝ×ℝ => parameterPower z.1 z.2) {z | 0 ≤ z.1} (1/q,a.u r)‖)*
          radialLogWeight r^j ≤ C*r^(-m) := by
  let m₁ := (m+min (shootingMassA family u) (shootingMassB family l))/2
  have hmin : m < min (shootingMassA family u) (shootingMassB family l) := lt_min hA hB
  have hmm : m < m₁ := by dsimp [m₁]; linarith
  have hm₁ : 0 < m₁ := by linarith
  have hmA : m₁ < shootingMassA family u := by
    dsimp [m₁]; linarith [min_le_left (shootingMassA family u) (shootingMassB family l)]
  have hmB : m₁ < shootingMassB family l := by
    dsimp [m₁]; linarith [min_le_right (shootingMassA family u) (shootingMassB family l)]
  let α := (m+m₁)/(2*m₁)
  have hα : 0 < α := div_pos (by linarith) (by positivity)
  have hα1 : α < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hαeq : α*m₁=(m+m₁)/2 := by dsimp [α]; field_simp
  have hgap : m < α*m₁ := by rw [hαeq]; linarith
  obtain ⟨R,δ₀,hR,hδ₀,hflux⟩ := finite_power_uniform_supercritical_flux family hl hu hmA hmB
  obtain ⟨δ₁,K,hδ₁,hK,hgrow⟩ := finite_power_uniform_log_growth family hl hu hm hA hB
  let A := |l|+|u|
  let B := A+m₁*Real.log R
  have hA0 : 0 ≤ A := add_nonneg (abs_nonneg _) (abs_nonneg _)
  obtain ⟨δ₂,D,hδ₂,hD,hN,hjet⟩ := parameterPower_full_uniform_bound N A (1-α)
    (by linarith) (by linarith)
  obtain ⟨E,hE,hpoly⟩ := polynomial_log_exponential_decay
    (parameterPowerPolynomialOrder N) j (A := B) hK.le hα.le hgap
  let δ := min δ₀ (min δ₁ δ₂)
  refine ⟨δ,2*D*E,lt_min hδ₀ (lt_min hδ₁ hδ₂),by positivity,
    (mul_le_mul_of_nonneg_left ((min_le_right δ₀ _).trans (min_le_right δ₁ δ₂))
      (Nat.cast_nonneg N)).trans_lt hN,?_⟩
  intro p q s hp hq hpd hqd hs a n hn r hr
  have hδ0 : δ ≤ δ₀ := min_le_left _ _
  have hδ1 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hcentU : ∀ t ≥ 0, a.u t ≤ A := by
    intro t ht
    have hh := (a.central_bounds t ht).1
    dsimp [A]
    linarith [hs.2,le_abs_self u,abs_nonneg l]
  have hcentV : ∀ t ≥ 0, a.v t ≤ A := fun t ht =>
    (a.central_bounds t ht).2.trans hA0
  have hf := hflux p q s hp hq (hpd.trans hδ0) (hqd.trans hδ0) hs a
  have hlogU := a.equation_u.log_upper_of_negative_flux
    (fun t _ => neg_nonpos.mpr (powerSource_nonneg p (a.v t)))
    hcentU hm₁.le hR hf.1.le hr
  have hlogV := a.equation_v.log_upper_of_negative_flux
    (fun t _ => neg_nonpos.mpr (powerSource_nonneg q (a.u t)))
    hcentV hm₁.le hR hf.2.le hr
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hg := hgrow p q s hp hq (hpd.trans hδ1) (hqd.trans hδ1) hs a r hr0
  have hgU : |a.u r| ≤ K*radialLogWeight r := by linarith [abs_nonneg (a.v r)]
  have hgV : |a.v r| ≤ K*radialLogWeight r := by linarith [abs_nonneg (a.u r)]
  have heU := hpoly r hr (a.u r) hgU hlogU
  have heV := hpoly r hr (a.v r) hgV hlogV
  have hjP := hjet n hn (1/p) (a.v r) (one_div_pos.mpr hp).le
    (hpd.trans hδ2) (hcentV r hr0)
  have hjQ := hjet n hn (1/q) (a.u r) (one_div_pos.mpr hq).le
    (hqd.trans hδ2) (hcentU r hr0)
  rw [show 1-(1-α)=α by ring] at hjP hjQ
  have hWj : 0 ≤ radialLogWeight r^j := pow_nonneg (radialLogWeight_pos hr0).le j
  have hpW := mul_le_mul_of_nonneg_right hjP hWj
  have hqW := mul_le_mul_of_nonneg_right hjQ hWj
  have heUD := mul_le_mul_of_nonneg_left heU hD.le
  have heVD := mul_le_mul_of_nonneg_left heV hD.le
  nlinarith only [hpW,hqW,heUD,heVD]

end RadialPower

#print axioms RadialPower.finite_power_uniform_mixed_source_jets
