import FiniteExpansionArgumentEnvelope
import FinitePowerUniformDecay

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- The original argument-derivative assertion, derived from actual finite
fluxes. The perturbations may be arbitrary bounded functions; no spatial
regularity of the perturbation is needed for this pointwise estimate. -/
theorem finite_power_uniform_shifted_argument_decay (family : ∀ s, RadialShooting.Solution s)
    (N : ℕ) {l u m H : ℝ} (hl : FiniteMass (family l)) (hu : FiniteMass (family u))
    (hm : 0 < m) (_hH : 0 ≤ H)
    (hA : m < shootingMassA family u) (hB : m < shootingMassB family l) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ (N:ℝ)*δ < 1 ∧ ∀ p q s : ℝ,
      0 < p → 0 < q → 1/p ≤ δ → 1/q ≤ δ → s ∈ Icc l u →
      ∀ a : PowerSolution p q s, ∀ n ≤ N, ∀ r ≥ 0, ∀ x y : ℝ,
      |x| ≤ H → |y| ≤ H →
      |iteratedDeriv n (powerSource p) (a.v r+x)|+
        |iteratedDeriv n (powerSource q) (a.u r+y)| ≤ C*(1+r)^(-m) := by
  let m₁ := (m+min (shootingMassA family u) (shootingMassB family l))/2
  have hmin : m < min (shootingMassA family u) (shootingMassB family l) := lt_min hA hB
  have hmm : m < m₁ := by dsimp [m₁]; linarith
  have hm₁ : 0 < m₁ := hm.trans hmm
  have hmA : m₁ < shootingMassA family u := by
    dsimp [m₁]; linarith [min_le_left (shootingMassA family u) (shootingMassB family l)]
  have hmB : m₁ < shootingMassB family l := by
    dsimp [m₁]; linarith [min_le_right (shootingMassA family u) (shootingMassB family l)]
  let α := m/m₁
  have hα : 0 < α := div_pos hm hm₁
  have hα1 : α < 1 := (div_lt_one hm₁).mpr hmm
  have hαm : α*m₁=m := div_mul_cancel₀ m hm₁.ne'
  obtain ⟨R,δ₀,hR,hδ₀,hflux⟩ := finite_power_uniform_supercritical_flux family hl hu hmA hmB
  let A := |l|+|u|
  let B := A+m₁*Real.log R
  have hAnonneg : 0 ≤ A := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hAB : A ≤ B := le_add_of_nonneg_right (mul_nonneg hm₁.le (Real.log_nonneg hR))
  obtain ⟨δ₁,D,hδ₁,hD,hN,harg⟩ := parameterPower_argument_exponential_envelope N (A+H) hα hα1
  let E := 2*D*Real.exp (α*(B+H))
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨min δ₀ δ₁,E*(2:ℝ)^m,lt_min hδ₀ hδ₁,
    mul_pos hE (Real.rpow_pos_of_pos (by norm_num) _),
    (mul_le_mul_of_nonneg_left (min_le_right δ₀ δ₁) (Nat.cast_nonneg N)).trans_lt hN,?_⟩
  intro p q s hp hq hpd hqd hs a n hn r hr x y hx hy
  have hcentU : ∀ t ≥ 0, a.u t ≤ A := by
    intro t ht
    have hh := (a.central_bounds t ht).1
    dsimp [A]
    linarith [hs.2,le_abs_self u,abs_nonneg l]
  have hcentV : ∀ t ≥ 0, a.v t ≤ A := fun t ht =>
    (a.central_bounds t ht).2.trans hAnonneg
  have hf := hflux p q s hp hq (hpd.trans (min_le_left _ _))
    (hqd.trans (min_le_left _ _)) hs a
  have hlogU : ∀ t ≥ 1, a.u t ≤ B-m₁*Real.log t := by
    intro t ht
    exact a.equation_u.log_upper_of_negative_flux
      (fun x _ => neg_nonpos.mpr (powerSource_nonneg p (a.v x))) hcentU hm₁.le hR hf.1.le ht
  have hlogV : ∀ t ≥ 1, a.v t ≤ B-m₁*Real.log t := by
    intro t ht
    exact a.equation_v.log_upper_of_negative_flux
      (fun x _ => neg_nonpos.mpr (powerSource_nonneg q (a.u x))) hcentV hm₁.le hR hf.2.le ht
  have hFp : parameterPower (1/p)=powerSource p := funext (parameterPower_inverse_eq_source hp)
  have hFq : parameterPower (1/q)=powerSource q := funext (parameterPower_inverse_eq_source hq)
  have hbP (t : ℝ) (ht : 0 ≤ t) :
      |iteratedDeriv n (powerSource p) (a.v t+x)| ≤ D*Real.exp (α*(a.v t+x)) := by
    rw [←hFp]
    exact harg n hn (1/p) (a.v t+x) (one_div_pos.mpr hp) (hpd.trans (min_le_right _ _))
      (by linarith [hcentV t ht,le_abs_self x])
  have hbQ (t : ℝ) (ht : 0 ≤ t) :
      |iteratedDeriv n (powerSource q) (a.u t+y)| ≤ D*Real.exp (α*(a.u t+y)) := by
    rw [←hFq]
    exact harg n hn (1/q) (a.u t+y) (one_div_pos.mpr hq) (hqd.trans (min_le_right _ _))
      (by linarith [hcentU t ht,le_abs_self y])
  apply one_add_power_tail_bound hE.le hm.le
    (f := fun t => |iteratedDeriv n (powerSource p) (a.v t+x)|+
      |iteratedDeriv n (powerSource q) (a.u t+y)|) (fun t ht => ?_) (fun t ht => ?_) r hr
  · have heU : Real.exp (α*(a.u t+y)) ≤ Real.exp (α*(B+H)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by linarith [hcentU t ht,le_abs_self y]) hα.le
    have heV : Real.exp (α*(a.v t+x)) ≤ Real.exp (α*(B+H)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by linarith [hcentV t ht,le_abs_self x]) hα.le
    have hu' := (hbQ t ht).trans (mul_le_mul_of_nonneg_left heU hD.le)
    have hv' := (hbP t ht).trans (mul_le_mul_of_nonneg_left heV hD.le)
    dsimp [E]
    linarith
  · have ht0 : 0 ≤ t := zero_le_one.trans ht
    have he : Real.exp (α*(B+H-m₁*Real.log t))=Real.exp (α*(B+H))*t^(-m) := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans_le ht),←Real.exp_add]
      congr 1
      calc
        _ = α*(B+H)-(α*m₁)*Real.log t := by ring
        _ = _ := by rw [hαm]; ring
    have heU : Real.exp (α*(a.u t+y)) ≤ Real.exp (α*(B+H-m₁*Real.log t)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by linarith [hlogU t ht,le_abs_self y]) hα.le
    have heV : Real.exp (α*(a.v t+x)) ≤ Real.exp (α*(B+H-m₁*Real.log t)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by linarith [hlogV t ht,le_abs_self x]) hα.le
    rw [he] at heU heV
    have hu' := (hbQ t ht0).trans (mul_le_mul_of_nonneg_left heU hD.le)
    have hv' := (hbP t ht0).trans (mul_le_mul_of_nonneg_left heV hD.le)
    dsimp [E]
    nlinarith

end RadialPower

#print axioms RadialPower.finite_power_uniform_shifted_argument_decay
