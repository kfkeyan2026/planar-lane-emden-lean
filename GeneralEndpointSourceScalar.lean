import AllPathSourceRobinPeakProduct

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section
open Filter
open scoped Topology

namespace PlanarPDE.GeneralEndpointSource

theorem endpoint_energy_scale {p q E : ℕ → ℝ} {K : ℝ}
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hr : Tendsto (fun n => q n / p n) atTop atTop)
    (hE : Tendsto (fun n => (2*p n*q n/(p n+q n))*E n) atTop (𝓝 K)) :
    Tendsto (fun n => p n*E n) atTop (𝓝 (K/2)) := by
  have hr₀ : Tendsto (fun n => p n / q n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inv_div] using
      tendsto_inv_atTop_zero.comp hr
  have hc : Tendsto (fun n => (1 + p n / q n) / 2)
      atTop (𝓝 ((1 : ℝ) / 2)) := by
    simpa only [Pi.add_apply, Pi.div_apply, add_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add hr₀).div_const (2 : ℝ)
  have ht : Tendsto
      (fun n => ((2*p n*q n/(p n+q n))*E n) *
        ((1 + p n / q n) / 2))
      atTop (𝓝 (K/2)) := by
    convert! hE.mul hc using 1;
      simp [div_eq_mul_inv]
  have hid : ∀ n,
      ((2*p n*q n/(p n+q n))*E n) *
        ((1 + p n / q n) / 2) = p n * E n := by
    intro n
    have hq₀ : q n ≠ 0 := ne_of_gt (hq n)
    have hs₀ : p n + q n ≠ 0 := ne_of_gt (add_pos (hp n) (hq n))
    field_simp [hq₀, hs₀]; ring
  simpa only [hid] using ht

theorem source_ratio_squeeze {E M a b F : ℕ → ℝ} {L : ℝ}
    (hE : ∀ n, 0 < E n) (hM : ∀ n, 0 < M n)
    (hlo : ∀ n, E n ≤ M n*b n) (hhi : ∀ n, b n ≤ E n*F n)
    (hMt : Tendsto M atTop (𝓝 1)) (hFt : Tendsto F atTop (𝓝 1))
    (hprod : Tendsto (fun n => a n*b n/(E n)^2) atTop (𝓝 L)) :
    Tendsto (fun n => b n/E n) atTop (𝓝 1) ∧
    Tendsto (fun n => a n/E n) atTop (𝓝 L) := by
  have hlow : ∀ n, 1 / M n ≤ b n / E n := by
    intro n
    apply (div_le_div_iff₀ (hM n) (hE n)).2
    simpa only [one_mul, mul_one, mul_comm] using hlo n
  have hupp : ∀ n, b n / E n ≤ F n := by
    intro n
    apply (div_le_iff₀ (hE n)).2
    simpa only [mul_comm] using hhi n
  have hlowt : Tendsto (fun n => 1 / M n) atTop (𝓝 (1 : ℝ)) := by
    convert! (tendsto_const_nhds (x := (1 : ℝ))).div hMt
      (one_ne_zero : (1 : ℝ) ≠ 0) using 1;
      simp
  have hb : Tendsto (fun n => b n / E n) atTop (𝓝 (1 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlowt hFt hlow hupp
  have hbpos : ∀ n, 0 < b n := by
    intro n
    by_contra h
    have hn : b n ≤ 0 := le_of_not_gt h
    have hm : M n * b n ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hM n)) hn
    linarith [hlo n, hE n]
  have ht : Tendsto
      (fun n => (a n*b n/(E n)^2) / (b n/E n))
      atTop (𝓝 L) := by
    convert! hprod.div hb (one_ne_zero : (1 : ℝ) ≠ 0) using 1;
      simp
  have hid : ∀ n,
      (a n*b n/(E n)^2) / (b n/E n) = a n/E n := by
    intro n
    have he₀ : E n ≠ 0 := ne_of_gt (hE n)
    have hb₀ : b n ≠ 0 := ne_of_gt (hbpos n)
    field_simp [he₀, hb₀]
  exact ⟨hb, by simpa only [hid] using ht⟩

theorem peak_liminf_of_source_ratio {E a N : ℕ → ℝ} {L : ℝ}
    (hL : 0 < L) (ha : ∀ n, 0 < a n)
    (hbound : ∀ n, E n ≤ N n*a n)
    (ht : Tendsto (fun n => a n/E n) atTop (𝓝 L)) :
    (((L⁻¹ : ℝ)) : EReal) ≤ liminf (fun n => ((N n : ℝ) : EReal)) atTop := by
  have hinv : Tendsto (fun n => E n / a n) atTop (𝓝 (L⁻¹)) := by
    simpa only [Pi.inv_apply, inv_div] using ht.inv₀ (ne_of_gt hL)
  have hbase := EReal.tendsto_coe.mpr hinv
  rw [← hbase.liminf_eq]
  have he : ∀ᶠ n in atTop,
      ((E n / a n : ℝ) : EReal) ≤ ((N n : ℝ) : EReal) := by
    apply Eventually.of_forall
    intro n
    have hn : E n / a n ≤ N n :=
      (div_le_iff₀ (ha n)).2 (hbound n)
    exact_mod_cast hn
  exact liminf_le_liminf he

end PlanarPDE.GeneralEndpointSource
