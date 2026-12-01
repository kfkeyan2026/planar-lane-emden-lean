import MatchingExchangeFactors
import FinitePowerExistence
import RadialEntireMassSymmetry
import RadialShootingParameterEstimates

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000

namespace RadialPower.MatchingExchange

noncomputable section

open RadialShooting

private lemma affine_dilate {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) {τ : ℝ} (hτ : 0 < τ)
    (D k : ℝ) :
    RegularEquation
      (fun r => (w (τ * r) + k) / D - k)
      (fun r => τ * dw (τ * r) / D)
      (fun r => τ ^ 2 / D * f (τ * r)) := by
  have hh := ((h.dilate_sub hτ 0).const_mul (1 / D)).const_add (k / D - k)
  have hw :
      (fun r => k / D - k + 1 / D * (w (τ * r) - 0)) =
        (fun r => (w (τ * r) + k) / D - k) := by
    funext r
    ring
  have hd :
      (fun r => 1 / D * (τ * dw (τ * r))) =
        (fun r => τ * dw (τ * r) / D) := by
    funext r
    ring
  have hf :
      (fun r => 1 / D * (τ ^ 2 * f (τ * r))) =
        (fun r => τ ^ 2 / D * f (τ * r)) := by
    funext r
    ring
  rw [hw, hd, hf] at hh
  exact hh

private lemma exchange_scale_source {m C D τ : ℝ}
    (hC : 0 < C) (hscale : τ ^ 2 * C ^ m / D = 1) :
    τ ^ 2 / D = C ^ (-m) := by
  rw [Real.rpow_neg hC.le, ← one_div]
  apply (eq_div_iff (Real.rpow_pos_of_pos hC m).ne').2
  calc
    τ ^ 2 / D * C ^ m = τ ^ 2 * C ^ m / D := by ring
    _ = 1 := hscale

theorem exchanged_power_solution {p q s : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hs : -q < s)
    (a : PowerSolution p q s) :
    let C := 1 + s / q
    let D := C ^ ((q + 1) / (p + 1))
    let τ := C ^ (-(p * q - 1) / (2 * (p + 1)))
    ∃ b : PowerSolution q p (p * (D⁻¹ - 1)),
      (∀ r, b.u r = (a.v (τ * r) + p) / D - p) ∧
      (∀ r, b.v r = (a.u (τ * r) + q) / C - q) := by
  let C : ℝ := 1 + s / q
  let D : ℝ := C ^ ((q + 1) / (p + 1))
  let τ : ℝ := C ^ (-(p * q - 1) / (2 * (p + 1)))
  change ∃ b : PowerSolution q p (p * (D⁻¹ - 1)),
    (∀ r, b.u r = (a.v (τ * r) + p) / D - p) ∧
    (∀ r, b.v r = (a.u (τ * r) + q) / C - q)
  obtain ⟨hC, hD, hτ, hscaleU, hscaleV, _⟩ :=
    exchange_factors hp hq hs
  change 0 < C at hC
  change 0 < D at hD
  change 0 < τ at hτ
  change τ ^ 2 * C ^ q / D = 1 at hscaleU
  change τ ^ 2 * D ^ p / C = 1 at hscaleV
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hU : τ ^ 2 / D = C ^ (-q) :=
    exchange_scale_source hC hscaleU
  have hV : τ ^ 2 / C = D ^ (-p) :=
    exchange_scale_source hD hscaleV
  have hcenter : (s + q) / C - q = 0 := by
    apply (sub_eq_zero).2
    apply (div_eq_iff hC.ne').2
    dsimp only [C]
    field_simp
    ring
  let b : PowerSolution q p (p * (D⁻¹ - 1)) :=
    { u := fun r => (a.v (τ * r) + p) / D - p
      v := fun r => (a.u (τ * r) + q) / C - q
      du := fun r => τ * a.dv (τ * r) / D
      dv := fun r => τ * a.du (τ * r) / C
      equation_u := by
        apply (affine_dilate a.equation_v hτ D p).congr_source
        intro r _
        rw [powerSource_affine_exchange hq0 hC, hU]
        ring
      equation_v := by
        apply (affine_dilate a.equation_u hτ C q).congr_source
        intro r _
        rw [powerSource_affine_exchange hp0 hD, hV]
        ring
      initial_u := by
        simp only [mul_zero, a.initial_v, zero_add]
        ring
      initial_v := by
        simpa only [mul_zero, a.initial_u] using hcenter
      initial_du := by
        simp only [mul_zero, a.initial_dv, zero_div]
      initial_dv := by
        simp only [mul_zero, a.initial_du, zero_div] }
  exact ⟨b, fun _ => rfl, fun _ => rfl⟩

theorem exchanged_power_solution_unique {p q s : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hs : -q < s)
    (a : PowerSolution p q s) :
    let C := 1 + s / q
    let D := C ^ ((q + 1) / (p + 1))
    let τ := C ^ (-(p * q - 1) / (2 * (p + 1)))
    ∀ b : PowerSolution q p (p * (D⁻¹ - 1)), ∀ r ≥ 0,
      b.u r = (a.v (τ * r) + p) / D - p ∧
      b.v r = (a.u (τ * r) + q) / C - q := by
  dsimp only
  obtain ⟨c, hcu, hcv⟩ := exchanged_power_solution hp hq hs a
  intro b r hr
  obtain ⟨hu, hv⟩ := power_solution_unique hq hp b c r hr
  exact ⟨hu.trans (hcu r), hv.trans (hcv r)⟩

end

end RadialPower.MatchingExchange
