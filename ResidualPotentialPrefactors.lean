import ResidualAmplitudeLower
import ProjectionPhysicalRemainder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
namespace RadialPower.Residual
open ProjectionCell

/-- The true potential prefactors have a common bound from the explicit
amplitude upper and lower estimates. -/
theorem actual_potential_prefactors_uniform {k₀ k₁ E : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hE : 0 ≤ E) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → |ell| ≤ E →
      2 ≤ p ∧ 2 ≤ κ*p ∧
      let L := p*concentrationRate κ+ell
      let A := amplitudeU p (κ*p) L
      let B := amplitudeV p (κ*p) L
      0 ≤ p*A/((κ*p)*B) ∧ p*A/((κ*p)*B) ≤ C ∧
      0 ≤ (κ*p)*B/(p*A) ∧ (κ*p)*B/(p*A) ≤ C := by
  obtain ⟨P,D,_C,hP,hD,_hC,hupper⟩ := actual_amplitudes_uniform_prefactors
    hk₀ hk (show (0:ℝ) ≤ 1/2 by norm_num) hE
  let b : ℝ := Real.exp (-(2*E+2/k₀+2*k₁+1))
  have hb : 0 < b := Real.exp_pos _
  have hk₁ : 0 < k₁ := hk₀.trans_le hk
  let C : ℝ := D/(k₀*b)+k₁*D/b
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨max P (max 2 (2/k₀)),C,hP.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ ell hp hκ hell
  have hpP : P ≤ p := (le_max_left _ _).trans hp
  have hp2 : 2 ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hkp : 2/k₀ ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < κ := hk₀.trans_le hκ.1
  have hq2 : 2 ≤ κ*p := by
    have hh := (div_le_iff₀ hk₀).mp hkp
    nlinarith [mul_nonneg (sub_nonneg.mpr hκ.1) hp0.le]
  obtain ⟨_,_,hlam⟩ := concentrationRate_compact_bounds hk₀ hκ
  have hlam0 : 0 ≤ concentrationRate κ := by dsimp [concentrationRate]; positivity
  obtain ⟨_,_,hA,hB,hAD,hBD,_,_⟩ := hupper p κ (concentrationRate κ) ell hpP hκ hlam hell
  obtain ⟨hbA,hbB⟩ := (uniform_compact_amplitude_lower k₀ k₁ E hk₀ hk hE).2
    p κ (concentrationRate κ) ell hp2 hq2 hκ hlam0 hell
  refine ⟨hp2,hq2,?_⟩
  dsimp only
  have hU : p*amplitudeU p (κ*p) (p*concentrationRate κ+ell)/
      ((κ*p)*amplitudeV p (κ*p) (p*concentrationRate κ+ell)) ≤ D/(k₀*b) := by
    calc
      _ = amplitudeU p (κ*p) (p*concentrationRate κ+ell)/
          (κ*amplitudeV p (κ*p) (p*concentrationRate κ+ell)) := by field_simp
      _ ≤ D/(κ*amplitudeV p (κ*p) (p*concentrationRate κ+ell)) :=
        div_le_div_of_nonneg_right hAD (mul_nonneg hk0.le hB.le)
      _ ≤ D/(k₀*b) := div_le_div_of_nonneg_left hD.le (mul_pos hk₀ hb)
        (mul_le_mul hκ.1 hbB hb.le hk0.le)
  have hV : (κ*p)*amplitudeV p (κ*p) (p*concentrationRate κ+ell)/
      (p*amplitudeU p (κ*p) (p*concentrationRate κ+ell)) ≤ k₁*D/b := by
    calc
      _ = (κ*amplitudeV p (κ*p) (p*concentrationRate κ+ell))/
          amplitudeU p (κ*p) (p*concentrationRate κ+ell) := by field_simp
      _ ≤ (k₁*D)/amplitudeU p (κ*p) (p*concentrationRate κ+ell) :=
        div_le_div_of_nonneg_right (mul_le_mul hκ.2 hBD hB.le hk₁.le) hA.le
      _ ≤ k₁*D/b := div_le_div_of_nonneg_left (mul_nonneg hk₁.le hD.le) hb hbA
  refine ⟨by positivity,?_,by positivity,?_⟩
  · exact hU.trans (by dsimp [C]; linarith [div_nonneg (mul_nonneg hk₁.le hD.le) hb.le])
  · exact hV.trans (by dsimp [C]; linarith [div_nonneg hD.le (mul_nonneg hk₀.le hb.le)])

end RadialPower.Residual
