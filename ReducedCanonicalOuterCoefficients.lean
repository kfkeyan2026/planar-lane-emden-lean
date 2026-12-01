import LinearMatchedMassLimits
import LinearActualAmplitudeLimits

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Set
namespace RadialPower.ReducedEquations
open Matching ProjectionCell ProjectedLinear Geometric

/-- The literal two coefficients in the manuscript's outer expansion. -/
def canonicalOuterCoefficientU (κ:ℝ):ℝ :=
  2*Real.pi*radialB κ*Real.exp (1/(1+κ))

def canonicalOuterCoefficientV (κ:ℝ):ℝ :=
  2*Real.pi*radialB κ*Real.exp (κ/(1+κ))

theorem canonical_outer_coefficients_pos {κ:ℝ} (hκ:0 < κ) :
    0 < canonicalOuterCoefficientU κ ∧ 0 < canonicalOuterCoefficientV κ := by
  have hb : 0 < radialB κ := by
    rw [(canonical_masses_closed_form hκ).2]
    positivity
  constructor
  · unfold canonicalOuterCoefficientU; positivity
  · unfold canonicalOuterCoefficientV; positivity

theorem canonical_outer_coefficients_product {κ:ℝ} (hκ:0 < κ) :
    canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ=
      (2*Real.pi*radialB κ)^2*Real.exp 1 := by
  have he : 1/(1+κ)+κ/(1+κ)=1 := by field_simp
  unfold canonicalOuterCoefficientU canonicalOuterCoefficientV
  calc
    _ = (2*Real.pi*radialB κ)^2*(Real.exp (1/(1+κ))*Real.exp (κ/(1+κ))) := by ring
    _ = _ := by rw [←Real.exp_add,he]

private theorem product_error_rate {a a₀ b b₀ D₁ D₂ K L p:ℝ}
    (hp:1 ≤ p) (hD₂:0 ≤ D₂) (_hK:0 ≤ K) (hL:0 ≤ L)
    (ha:|a-a₀| ≤ D₁*((1+Real.log p)/p)) (ha₀:|a₀| ≤ L)
    (hb:|b-b₀| ≤ D₂/p) (hb₀:|b₀| ≤ K) :
    |a*b-a₀*b₀| ≤ ((D₂+K)*D₁+L*D₂)*((1+Real.log p)/p) := by
  have hp0:0 < p := lt_of_lt_of_le zero_lt_one hp
  have hs : D₂/p ≤ D₂*((1+Real.log p)/p) := by
    have hl:=Real.log_nonneg hp
    have hh:D₂/p ≤ D₂*(1+Real.log p)/p :=
      div_le_div_of_nonneg_right (by nlinarith) hp0.le
    simpa only [mul_div_assoc] using hh
  have hbp:|b| ≤ D₂+K := calc
    |b| = |(b-b₀)+b₀| := by ring_nf
    _ ≤ |b-b₀|+|b₀| := abs_add_le _ _
    _ ≤ D₂/p+K := add_le_add hb hb₀
    _ ≤ D₂+K := add_le_add (div_le_self hD₂ hp) le_rfl
  calc
    |a*b-a₀*b₀| = |(a-a₀)*b+a₀*(b-b₀)| := by ring_nf
    _ ≤ |a-a₀| *|b|+|a₀| *|b-b₀| := by simpa only [abs_mul] using abs_add_le ((a-a₀)*b) (a₀*(b-b₀))
    _ ≤ (D₁*((1+Real.log p)/p))*(D₂+K)+L*(D₂/p) :=
      add_le_add (mul_le_mul ha hbp (abs_nonneg _) ((abs_nonneg _).trans ha))
        (mul_le_mul ha₀ hb (abs_nonneg _) hL)
    _ ≤ (D₁*((1+Real.log p)/p))*(D₂+K)+L*(D₂*((1+Real.log p)/p)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hL)
    _ = _ := by ring

/-- Common quantitative rate for the actual amplitudes times the actual masses
of the matched finite profiles, with their true shifted shooting parameter. -/
theorem actual_outer_coefficients_uniform_log_rate {k₀ k₁ m l u E:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀)
    (hk:k₀ ≤ k₁) (hE:0 ≤ E) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧ ∀p κ ell t:ℝ,
      P ≤ p → κ∈Icc k₀ k₁ → |ell| ≤ E → |t| ≤ E →
      ∀hp:1 < p,∀hq:1 < κ*p,
      |p*(2*Real.pi*amplitudeU p (κ*p) (p*concentrationRate κ+ell)*
        massA (matchedProfile p κ t hp hq)/(κ*p))-canonicalOuterCoefficientU κ|+
      |p*(2*Real.pi*amplitudeV p (κ*p) (p*concentrationRate κ+ell)*
        massB (matchedProfile p κ t hp hq)/p)-canonicalOuterCoefficientV κ|
      ≤ C*(1+Real.log p)/p := by
  obtain ⟨PA,DA,hPA,hDA,hamp⟩ := actual_amplitudes_uniform_log_rate hk₀ hk hE
  obtain ⟨PM,DM,hPM,hDM,hmass⟩ := actual_matched_masses_uniform_error hJ hk₀ hk hE
  obtain ⟨d,K,_hd,hK,hbound⟩ := radial_jacobian_uniform hk₀ hk
  let C₀ := (DM+K)*DA+Real.exp 1*DM
  have hC₀:0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨PA+PM,2*Real.pi*C₀*(1+1/k₀),by positivity,by positivity,?_⟩
  intro p κ ell t hpP hκ hell ht hp hq
  have hκ0:0 < κ := hk₀.trans_le hκ.1
  have hp0:0 < p := by linarith
  have hp1:1 ≤ p := hp.le
  obtain ⟨_hp2,_hq2,ha⟩ := hamp p κ ell (by linarith) hκ hell
  have hb:=hmass p κ t (by linarith) hκ ht hp hq
  have hcanon:=hbound κ hκ
  have hU : |amplitudeU p (κ*p) (p*concentrationRate κ+ell)-Real.exp (1/(1+κ))| ≤ DA*((1+Real.log p)/p) := by
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (by simpa only [mul_div_assoc] using ha)
  have hV : |amplitudeV p (κ*p) (p*concentrationRate κ+ell)-Real.exp (κ/(1+κ))| ≤ DA*((1+Real.log p)/p) := by
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (by simpa only [mul_div_assoc] using ha)
  have hma : |massA (matchedProfile p κ t hp hq)-radialA κ| ≤ DM/p :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans hb
  have hmb : |massB (matchedProfile p κ t hp hq)-radialB κ| ≤ DM/p :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans hb
  have heU : |Real.exp (1/(1+κ))| ≤ Real.exp 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have heV : |Real.exp (κ/(1+κ))| ≤ Real.exp 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hpu:=product_error_rate hp1 hDM.le hK.le (Real.exp_pos 1).le hU heU hma hcanon.2.1
  have hpv:=product_error_rate hp1 hDM.le hK.le (Real.exp_pos 1).le hV heV hmb hcanon.2.2.1
  have hbal : radialA κ/κ=radialB κ := by
    rw [(canonical_masses_closed_form hκ0).1,(canonical_masses_closed_form hκ0).2]
    field_simp
    ring
  let eU:=amplitudeU p (κ*p) (p*concentrationRate κ+ell)*massA (matchedProfile p κ t hp hq)-Real.exp (1/(1+κ))*radialA κ
  let eV:=amplitudeV p (κ*p) (p*concentrationRate κ+ell)*massB (matchedProfile p κ t hp hq)-Real.exp (κ/(1+κ))*radialB κ
  have hidU : p*(2*Real.pi*amplitudeU p (κ*p) (p*concentrationRate κ+ell)*
      massA (matchedProfile p κ t hp hq)/(κ*p))-canonicalOuterCoefficientU κ=(2*Real.pi)*eU/κ := by
    unfold canonicalOuterCoefficientU
    rw [←hbal]
    dsimp [eU]
    field_simp
  have hidV : p*(2*Real.pi*amplitudeV p (κ*p) (p*concentrationRate κ+ell)*
      massB (matchedProfile p κ t hp hq)/p)-canonicalOuterCoefficientV κ=(2*Real.pi)*eV := by
    unfold canonicalOuterCoefficientV
    dsimp [eV]
    field_simp
  rw [hidU,hidV]
  simp only [abs_div,abs_mul,abs_of_pos hκ0,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hdiv : |eU|/κ ≤ |eU|/k₀ := div_le_div_of_nonneg_left (abs_nonneg _) hk₀ hκ.1
  calc
    _ = (2*Real.pi)*(|eU|/κ+|eV|) := by ring
    _ ≤ (2*Real.pi)*(|eU|/k₀+|eV|) := mul_le_mul_of_nonneg_left (add_le_add hdiv le_rfl) (by positivity)
    _ ≤ (2*Real.pi)*(C₀*((1+Real.log p)/p)/k₀+C₀*((1+Real.log p)/p)) :=
      mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right hpu hk₀.le) hpv) (by positivity)
    _ = _ := by ring

end RadialPower.ReducedEquations
