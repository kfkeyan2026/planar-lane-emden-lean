import OwnMassGreenScalar
import OwnMassGreenEnergyWindow
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter PlanarPDE.OwnMassGreen
open scoped Topology
namespace PlanarArxiv.Regularity

theorem exists_local_energy_threshold {C : ℝ} (hC : 0<C) (D : ℝ) :
    ∃ ε : ℝ, 0<ε ∧ ∀p P J : ℝ, 2≤p → 0<P → 0≤J → p/P≤D → P*J≤ε →
      C*(p+1)*J^(p/(p+1))≤1/4 := by
  let d := max D 1
  let δ := min 1 (1/(8*C*Real.exp 1))
  have hd : 0<d := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hδ : 0<δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ≤1 := min_le_left _ _
  have hδC : δ≤1/(8*C*Real.exp 1) := min_le_right _ _
  refine ⟨δ^2/d,by positivity,?_⟩
  intro p P J hp hP hJ hpD hPJ
  have hp0 : 0<p := by linarith
  have hpbound : p≤d*P := (div_le_iff₀ hP).mp (hpD.trans (le_max_left _ _))
  have ht0 : 0≤p*J := mul_nonneg hp0.le hJ
  have htδ : p*J≤δ^2 := by
    have h := (le_div_iff₀ hd).mp hPJ
    nlinarith only [mul_le_mul_of_nonneg_right hpbound hJ,h]
  have ht1 : p*J≤1 := htδ.trans (by nlinarith)
  have h := localized_holder_energy_budget (p:=p) (E:=1/p) (A:=1) (theta:=p*J)
    hp (by positivity) zero_lt_one le_rfl ht0 ht1
  have he : 1/p*(p*J)=J := by field_simp
  rw [he,max_self,mul_one] at h
  have hroot : (p*J)^((1:ℝ)/2)≤δ := by
    rw [←Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt htδ).trans_eq (Real.sqrt_sq hδ.le)
  have hδsmall : 2*C*Real.exp 1*δ≤1/4 := by
    have h := (le_div_iff₀ (by positivity : 0<8*C*Real.exp 1)).mp hδC
    nlinarith only [h]
  calc
    C*(p+1)*J^(p/(p+1)) ≤ C*((2*Real.exp 1)*(p*J)^((1:ℝ)/2)) := by
      nlinarith only [mul_le_mul_of_nonneg_left h hC.le]
    _ ≤ 2*C*Real.exp 1*δ := by
      nlinarith only [mul_le_mul_of_nonneg_left hroot (show 0≤2*C*Real.exp 1 by positivity)]
    _ ≤ 1/4 := hδsmall

theorem half_power_le_inverse {b : ℝ} (hb : 0<b) :
    (1/2 : ℝ)^b≤1/(b*Real.log 2) := by
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have he : b*Real.log 2≤Real.exp (b*Real.log 2) := by
    linarith only [Real.add_one_le_exp (b*Real.log 2)]
  rw [Real.rpow_def_of_pos (by norm_num : 0<(1/2:ℝ))]
  have hlog : Real.log (1/2 : ℝ)= -Real.log 2 := by norm_num [Real.log_div]
  rw [hlog,neg_mul,Real.exp_neg]
  simpa only [one_div,mul_comm] using one_div_le_one_div_of_le (mul_pos hb hl) he

theorem minimum_le_harmonic {p q : ℝ} (hp : 0<p) (hq : 0<q) :
    min p q≤2*p*q/(p+q) := by
  rcases le_total p q with h|h
  · rw [min_eq_left h]; exact (harmonic_exponent_between hp h).1
  · rw [min_eq_right h]
    convert (harmonic_exponent_between hq h).1 using 1; ring

end PlanarArxiv.Regularity
