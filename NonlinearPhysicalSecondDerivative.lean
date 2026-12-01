import ResidualPhysicalPower

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
namespace RadialPower.Residual
open PowerParameter ProjectionCell

/-- The genuine first derivative, including at the positive-part threshold. -/
theorem positive_part_power_hasDerivAt {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0)^p) (p*(max x 0)^(p-1)) x := by
  have hh := positivePowerLog_hasDerivAt_a (a := x) 0 hp
  simpa only [positivePowerLogDa, Nat.cast_zero, zero_mul, add_zero,
    positivePowerLog_zero_eq_max_rpow (show 0 < p by linarith),
    positivePowerLog_zero_eq_max_rpow (show 0 < p-1 by linarith)] using hh

theorem deriv_positive_part_power {p : ℝ} (hp : 1 < p) (x : ℝ) :
    deriv (fun t : ℝ => (max t 0)^p) x = p*(max x 0)^(p-1) :=
  (positive_part_power_hasDerivAt hp x).deriv

/-- The actual second derivative is valid also when the shifted argument is zero. -/
theorem second_deriv_positive_part_power {p : ℝ} (hp : 2 < p) (x : ℝ) :
    deriv (deriv (fun t : ℝ => (max t 0)^p)) x =
      p*(p-1)*(max x 0)^(p-2) := by
  have he : deriv (fun t : ℝ => (max t 0)^p) =
      fun t : ℝ => p*(max t 0)^(p-1) := by
    funext t
    exact deriv_positive_part_power (by linarith) t
  rw [he]
  have hd := (positive_part_power_hasDerivAt (show 1 < p-1 by linarith) x).const_mul p
  convert! hd.deriv using 1
  rw [show p-1-1 = p-2 by ring]
  ring

theorem positive_part_power_differentiable_twice {p : ℝ} (hp : 2 < p) :
    Differentiable ℝ (fun t : ℝ => (max t 0)^p) ∧
      Differentiable ℝ (deriv (fun t : ℝ => (max t 0)^p)) := by
  have he : deriv (fun t : ℝ => (max t 0)^p) =
      fun t : ℝ => p*(max t 0)^(p-1) := by
    funext t
    exact deriv_positive_part_power (by linarith) t
  refine ⟨fun x => (positive_part_power_hasDerivAt (by linarith) x).differentiableAt,?_⟩
  rw [he]
  exact fun x => ((positive_part_power_hasDerivAt (show 1 < p-1 by linarith) x).const_mul p).differentiableAt

theorem second_deriv_powerSource {p : ℝ} (hp : 2 < p) (z : ℝ) :
    deriv (deriv (powerSource p)) z =
      ((p-1)/p)*(max (1+z/p) 0)^(p-2) := by
  have he : deriv (powerSource p) = fun t : ℝ => (max (1+t/p) 0)^(p-1) := by
    funext t
    exact deriv_powerSource (by linarith) t
  rw [he]
  have hd := (positive_part_power_hasDerivAt (show 1 < p-1 by linarith) (1+z/p)).comp z
    (((hasDerivAt_id z).div_const p).const_add 1)
  convert! hd.deriv using 1
  rw [show p-1-1 = p-2 by ring]
  ring

/-- Exact physical scaling of the actual second derivative; no derivative jet is postulated. -/
theorem scaled_cell_second_derivative {p B : ℝ} (hp : 2 < p) (hB : 0 < B) (z : ℝ) :
    deriv (deriv (fun t : ℝ => (max t 0)^p)) ((B/p)*(p+z)) =
      (p/B)^2*B^p*deriv (deriv (powerSource p)) z := by
  have hp0 : 0 < p := by linarith
  have he : (B/p)*(p+z) = B*(1+z/p) := by field_simp
  rw [second_deriv_positive_part_power hp, he, ← mul_zero B,
    ← mul_max_of_nonneg _ _ hB.le, Real.mul_rpow hB.le (le_max_right _ _),
    Real.rpow_sub hB p 2, Real.rpow_two, second_deriv_powerSource hp]
  field_simp

/-- Literal amplitudes and scales supply the two physical second-derivative factors. -/
theorem actual_physical_second_derivative_factors {p q : ℝ} (hp : 2 < p) (hq : 2 < q)
    (L z w : ℝ) :
    let A := amplitudeU p q L
    let B := amplitudeV p q L
    let δ := Real.exp (-L)
    δ^2*deriv (deriv (fun t : ℝ => (max t 0)^p)) ((B/p)*(p+z)) =
      (p*A/(q*B))*(p/B)*deriv (deriv (powerSource p)) z ∧
    δ^2*deriv (deriv (fun t : ℝ => (max t 0)^q)) ((A/q)*(q+w)) =
      (q*B/(p*A))*(q/A)*deriv (deriv (powerSource q)) w := by
  dsimp only
  obtain ⟨hA,hB,hbalU,hbalV⟩ := actual_amplitude_balances
    (show 1 < p by linarith) (show 1 < q by linarith) L
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hδ : Real.exp (-L) ≠ 0 := Real.exp_ne_zero _
  have heB : (amplitudeV p q L)^p = amplitudeU p q L/(q*(Real.exp (-L))^2) := by
    apply (eq_div_iff (mul_ne_zero hq0.ne' (pow_ne_zero 2 hδ))).mpr
    have hh := (div_eq_iff hA.ne').mp hbalU
    nlinarith
  have heA : (amplitudeU p q L)^q = amplitudeV p q L/(p*(Real.exp (-L))^2) := by
    apply (eq_div_iff (mul_ne_zero hp0.ne' (pow_ne_zero 2 hδ))).mpr
    have hh := (div_eq_iff hB.ne').mp hbalV
    nlinarith
  constructor
  · rw [scaled_cell_second_derivative hp hB, heB]
    field_simp
  · rw [scaled_cell_second_derivative hq hA, heA]
    field_simp

end RadialPower.Residual
