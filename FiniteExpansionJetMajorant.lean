import RadialAllLogMoments
import PowerParameterComplete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower

/-- Polynomial factors and the exponential loss in parameter-power jets
are absorbed by one positive logarithmic perturbation of the base profile. -/
theorem perturbed_power_polynomial_majorant (M j : ℕ) {W w v K η ζ e : ℝ}
    (hW : 1 ≤ W) (hK : 0 ≤ K) (hη : 0 ≤ η) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hw : |w| ≤ K*W) (hv : |v| ≤ η) (hslack : ζ*K+η ≤ e) :
    (1+|w+W*v|^M)*Real.exp ((1-ζ)*(w+W*v))*W^j ≤
      (1+(K+η)^M)*W^(M+j)*Real.exp (w+e*W) := by
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hκ : 0 ≤ K+η := add_nonneg hK hη
  have hz : |w+W*v| ≤ (K+η)*W := by
    have ht := abs_add_le w (W*v)
    rw [abs_mul,abs_of_nonneg hW0] at ht
    nlinarith [mul_le_mul_of_nonneg_left hv hW0]
  have hp : 1+|w+W*v|^M ≤ (1+(K+η)^M)*W^M := by
    have hpow := pow_le_pow_left₀ (abs_nonneg (w+W*v)) hz M
    rw [mul_pow] at hpow
    have hWM : 1 ≤ W^M := one_le_pow₀ hW
    nlinarith
  have hbase := mul_le_mul_of_nonneg_left ((neg_le_abs w).trans hw) hζ
  have hpert := mul_le_mul_of_nonneg_left ((le_abs_self v).trans hv)
    (mul_nonneg (sub_nonneg.mpr hζ1) hW0)
  have hηζ : 0 ≤ ζ*η*W := by positivity
  have hslack' := mul_le_mul_of_nonneg_right hslack hW0
  have he : (1-ζ)*(w+W*v) ≤ w+e*W := by nlinarith
  calc
    _ ≤ ((1+(K+η)^M)*W^M)*Real.exp (w+e*W)*W^j := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hW0 j)
      exact mul_le_mul hp (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem perturbed_power_polynomial_integrable_majorant (M j : ℕ)
    {w v : ℝ → ℝ} {K η ζ e : ℝ}
    (hK : 0 ≤ K) (hη : 0 ≤ η) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hw : ∀ r > 0, |w r| ≤ K*radialLogWeight r)
    (hv : ∀ r > 0, |v r| ≤ η) (hslack : ζ*K+η ≤ e)
    (hi : IntegrableOn (fun r => radialSourceWeight r*radialLogWeight r^(M+j)*
      Real.exp (w r+e*radialLogWeight r)) (Ioi 0)) :
    let G := fun r => (1+(K+η)^M)*radialLogWeight r^(M+j)*
      Real.exp (w r+e*radialLogWeight r)
    IntegrableOn (fun r => radialSourceWeight r*G r) (Ioi 0) ∧
      ∀ r > 0, (1+|w r+radialLogWeight r*v r|^M)*
        Real.exp ((1-ζ)*(w r+radialLogWeight r*v r))*radialLogWeight r^j ≤ G r := by
  dsimp only
  constructor
  · have hi' : IntegrableOn (fun r => (1+(K+η)^M)*
        (radialSourceWeight r*radialLogWeight r^(M+j)*Real.exp (w r+e*radialLogWeight r)))
        (Ioi 0) := hi.const_mul (1+(K+η)^M)
    apply hi'.congr_fun _ measurableSet_Ioi
    intro r hr; ring
  · intro r hr
    exact perturbed_power_polynomial_majorant M j (radialLogWeight_ge_one hr.le)
      hK hη hζ hζ1 (hw r hr) (hv r hr) hslack

theorem exists_jet_perturbation_slack {K e : ℝ} (hK : 0 ≤ K) (he : 0 < e) :
    ∃ ζ η : ℝ, 0 < ζ ∧ ζ < 1 ∧ 0 < η ∧ ζ*K+η ≤ e := by
  let ζ := min (1/2) (e/(4*(K+1)))
  have hζ : 0 < ζ := lt_min (by norm_num) (div_pos he (by positivity))
  have hζ1 : ζ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hζe : ζ*(4*(K+1)) ≤ e :=
    (le_div_iff₀ (by positivity : 0 < 4*(K+1))).mp (min_le_right _ _)
  refine ⟨ζ,e/2,hζ,hζ1,by linarith,?_⟩
  nlinarith

end RadialPower

#print axioms RadialPower.perturbed_power_polynomial_majorant
#print axioms RadialPower.perturbed_power_polynomial_integrable_majorant
#print axioms RadialPower.exists_jet_perturbation_slack
