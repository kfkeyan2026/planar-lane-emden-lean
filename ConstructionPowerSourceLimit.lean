import PowerParameterZeroSmooth
import ResidualPhysicalPower
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace RadialPower

theorem powerSource_tendsto_exp_of_exponent
    {p z : ℕ → ℝ} {z₀ : ℝ} (hp : Tendsto p atTop atTop)
    (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n => powerSource (p n) (z n)) atTop (𝓝 (Real.exp z₀)) := by
  have hp_pos : ∀ᶠ n in atTop, 0 < p n :=
    hp.eventually (eventually_gt_atTop (0 : ℝ))
  have hinv : Tendsto (fun n => (p n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hp
  have hpair :
      Tendsto (fun n => ((p n)⁻¹, z n)) atTop (𝓝 ((0 : ℝ), z₀)) :=
    hinv.prodMk_nhds hz
  have hwithin :
      Tendsto (fun n => ((p n)⁻¹, z n)) atTop
        (𝓝[{x : ℝ × ℝ | 0 ≤ x.1}] ((0 : ℝ), z₀)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hpair, ?_⟩
    filter_upwards [hp_pos] with n hn
    exact (inv_pos.mpr hn).le
  have hc :
      Tendsto (fun x : ℝ × ℝ => parameterPower x.1 x.2)
        (𝓝[{x : ℝ × ℝ | 0 ≤ x.1}] ((0 : ℝ), z₀))
        (𝓝 (parameterPower 0 z₀)) :=
    (parameterPower_contDiffWithinAt_zero z₀).continuousWithinAt
  have hlim :
      Tendsto (fun n => parameterPower (p n)⁻¹ (z n)) atTop
        (𝓝 (Real.exp z₀)) := by
    simpa only [Function.comp_def, parameterPower_zero] using hc.comp hwithin
  apply hlim.congr'
  filter_upwards [hp_pos] with n hn
  simpa only [one_div, inv_inv] using
    parameterPower_eq_source (inv_pos.mpr hn) (z n)

namespace Residual

open ProjectionCell

theorem actual_energy_prefactors {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (L z w : ℝ) :
    let A := amplitudeU p q L
    let B := amplitudeV p q L
    let δ := Real.exp (-L)
    δ^2*p*(max ((B/p)*(p+z)) 0)^(p+1)=
      (p*A/q)*powerSource p z*max ((B/p)*(p+z)) 0 ∧
    δ^2*p*(max ((A/q)*(q+w)) 0)^(q+1)=
      B*powerSource q w*max ((A/q)*(q+w)) 0 := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hf := actual_physical_power_factors hp hq L z w
  dsimp only at hf ⊢
  constructor
  · rw [Real.rpow_add_one'
      (le_max_right ((amplitudeV p q L / p) * (p + z)) 0)
      (show p + 1 ≠ 0 by linarith), hf.1]
    field_simp [hq0.ne', Real.exp_ne_zero (-L)]
  · rw [Real.rpow_add_one'
      (le_max_right ((amplitudeU p q L / q) * (q + w)) 0)
      (show q + 1 ≠ 0 by linarith), hf.2.1]
    field_simp [hp0.ne', Real.exp_ne_zero (-L)]

theorem scalar_energy_limit
    {p κ A B u v : ℕ → ℝ} {κ₀ A₀ B₀ u₀ v₀ : ℝ}
    (hp : Tendsto p atTop atTop) (hk : Tendsto κ atTop (𝓝 κ₀)) (hk0 : 0 < κ₀)
    (hA : Tendsto A atTop (𝓝 A₀)) (hB : Tendsto B atTop (𝓝 B₀))
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀))
    (hA0 : 0 < A₀) (hB0 : 0 < B₀) :
    Tendsto (fun n => (A n/κ n)*powerSource (p n) (v n)*
      max ((B n/p n)*(p n+v n)) 0) atTop
      (𝓝 (A₀*B₀/κ₀*Real.exp v₀)) ∧
    Tendsto (fun n => B n*powerSource (κ n*p n) (u n)*
      max ((A n/(κ n*p n))*(κ n*p n+u n)) 0) atTop
      (𝓝 (A₀*B₀*Real.exp u₀)) := by
  have hcell :
      ∀ {d c t : ℕ → ℝ} {c₀ t₀ : ℝ},
        Tendsto d atTop atTop →
        Tendsto c atTop (𝓝 c₀) →
        Tendsto t atTop (𝓝 t₀) →
        0 < c₀ →
        Tendsto (fun n => max ((c n / d n) * (d n + t n)) 0)
          atTop (𝓝 c₀) := by
    intro d c t c₀ t₀ hd hc ht hc0
    have hratio : Tendsto (fun n => t n / d n) atTop (𝓝 (0 : ℝ)) := by
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
        ht.mul (tendsto_inv_atTop_zero.comp hd)
    have hnormalized :
        Tendsto (fun n => c n * (1 + t n / d n)) atTop (𝓝 c₀) := by
      simpa only [add_zero, mul_one] using
        hc.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hratio)
    have hphysical :
        Tendsto (fun n => (c n / d n) * (d n + t n)) atTop (𝓝 c₀) := by
      apply hnormalized.congr'
      filter_upwards [hd.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
      field_simp [ne_of_gt hn]
    simpa only [max_eq_left hc0.le] using
      hphysical.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hkp : Tendsto (fun n => κ n * p n) atTop atTop :=
    hk.pos_mul_atTop hk0 hp
  have hcellB :
      Tendsto (fun n => max ((B n / p n) * (p n + v n)) 0)
        atTop (𝓝 B₀) :=
    hcell hp hB hv hB0
  have hcellA :
      Tendsto (fun n => max ((A n / (κ n * p n)) * (κ n * p n + u n)) 0)
        atTop (𝓝 A₀) :=
    hcell hkp hA hu hA0
  have hsourceV := powerSource_tendsto_exp_of_exponent hp hv
  have hsourceU := powerSource_tendsto_exp_of_exponent hkp hu
  have hfirst := ((hA.div hk hk0.ne').mul hsourceV).mul hcellB
  have hsecond := (hB.mul hsourceU).mul hcellA
  have he₁ :
      (A₀ / κ₀ * Real.exp v₀) * B₀ = A₀ * B₀ / κ₀ * Real.exp v₀ := by
    ring
  have he₂ :
      (B₀ * Real.exp u₀) * A₀ = A₀ * B₀ * Real.exp u₀ := by
    ring
  rw [he₁] at hfirst
  rw [he₂] at hsecond
  exact ⟨hfirst, hsecond⟩

end Residual
end RadialPower
